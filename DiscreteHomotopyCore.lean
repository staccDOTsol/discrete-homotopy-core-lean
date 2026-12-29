/-
  DiscreteHomotopyCore.lean
  Standalone zero-import Lean 4.37.1 formalization of the finite graph
  and cube-coloring combinatorial lemmas from arXiv:2612.44664v1
  (Sergei O. Ivanov and Xiaomeng Xu, "The discrete homotopy hypothesis
  fails for undirected graphs", December 28, 2026):
  - The 7-vertex, 8-edge graph Theta (three internally disjoint paths of
    lengths 2, 3, 3): simplicity, degrees, Betti number 2, connectedness,
    and girth 5 (no triangles and no 4-cycles, hence trivial 2-cube filling).
  - The cube-rounding parity lemma from Lemma `lem:two-roundings`: in any
    cube of dimension at most 2, opposite-color vertices differ in exactly
    one coordinate (hence are adjacent in the cubical graph).
  - General grid-parity flip lemma for arbitrary dimension `n`.

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace DiscreteHomotopyCore

/-! ## Section 1: The seven-vertex graph `Theta` (`fig:theta`) -/

/-- Vertices of `Theta`: endpoints `0` (L), `6` (R),
    path 1 (length 2): `0 - 1 - 6`,
    path 2 (length 3): `0 - 2 - 3 - 6`,
    path 3 (length 3): `0 - 4 - 5 - 6`. -/
def thetaEdges : List (Nat × Nat) :=
  [(0, 1), (1, 6), (0, 2), (2, 3), (3, 6), (0, 4), (4, 5), (5, 6)]

def thetaAdj (u v : Nat) : Bool :=
  thetaEdges.contains (u, v) || thetaEdges.contains (v, u)

def thetaVerts : List Nat := [0, 1, 2, 3, 4, 5, 6]

def thetaDeg (u : Nat) : Nat :=
  (thetaVerts.filter (fun v => thetaAdj u v)).length

/-- Basic simplicity, size, degree, and Euler-characteristic (`b_1 = 2`) checks for `Theta`. -/
theorem theta_basic_properties :
    thetaVerts.length = 7 ∧
    thetaEdges.length = 8 ∧
    thetaEdges.length + 1 - thetaVerts.length = 2 ∧
    thetaVerts.all (fun u => !thetaAdj u u) = true ∧
    thetaVerts.all (fun u => thetaVerts.all (fun v => thetaAdj u v == thetaAdj v u)) = true ∧
    thetaDeg 0 = 3 ∧ thetaDeg 6 = 3 ∧
    [1, 2, 3, 4, 5].all (fun u => thetaDeg u == 2) = true ∧
    (thetaVerts.map thetaDeg).foldl (· + ·) 0 = 2 * thetaEdges.length := by
  decide

/-- `Theta` is triangle-free and 4-cycle-free (every simple cycle has length >= 5),
    and contains an explicit 5-cycle `0 - 1 - 6 - 3 - 2 - 0` and 6-cycle `0 - 2 - 3 - 6 - 5 - 4 - 0`. -/
theorem theta_girth_five :
    -- No 3-cycles
    thetaVerts.all (fun a => thetaVerts.all (fun b => thetaVerts.all (fun c =>
      !(thetaAdj a b && thetaAdj b c && thetaAdj c a)))) = true ∧
    -- No simple 4-cycles (with a != c and b != d)
    thetaVerts.all (fun a => thetaVerts.all (fun b => thetaVerts.all (fun c =>
      thetaVerts.all (fun d =>
        !(a != c && b != d &&
          thetaAdj a b && thetaAdj b c && thetaAdj c d && thetaAdj d a))))) = true ∧
    -- Explicit 5-cycle witness
    (thetaAdj 0 1 && thetaAdj 1 6 && thetaAdj 6 3 && thetaAdj 3 2 && thetaAdj 2 0) = true ∧
    -- Explicit 6-cycle witness
    (thetaAdj 0 2 && thetaAdj 2 3 && thetaAdj 3 6 && thetaAdj 6 5 && thetaAdj 5 4 && thetaAdj 4 0) = true := by
  decide

/-- `Theta` is connected with diameter 3 (every pair of vertices has a walk of length <= 3). -/
theorem theta_connected_diam_3 :
    thetaVerts.all (fun u => thetaVerts.all (fun v =>
      u == v || thetaAdj u v ||
      thetaVerts.any (fun w => thetaAdj u w && thetaAdj w v) ||
      thetaVerts.any (fun w1 => thetaVerts.any (fun w2 =>
        thetaAdj u w1 && thetaAdj w1 w2 && thetaAdj w2 v)))) = true := by
  decide

/-! ## Section 2: Cube-rounding parity lemma (`Lemma lem:two-roundings`) -/

/-- In any cube of dimension at most 2, two vertices whose Hamming distance `d`
    is at most 2 and odd must have `d = 1` (hence are adjacent in the cube graph). -/
theorem cube_dim_le_2_odd_diff_eq_1 (d : Nat) (hle : d ≤ 2) (hodd : d % 2 = 1) :
    d = 1 := by
  omega

/-- Exact check for the standard 2-cube `{0,1}^2`: any two vertices of opposite parity
    `(x1 + x2) % 2 != (y1 + y2) % 2` differ in exactly one coordinate. -/
theorem cube2_opposite_color_adj (x1 x2 y1 y2 : Bool)
    (hpar : ((if x1 then 1 else 0) + (if x2 then 1 else 0)) % 2 ≠
            ((if y1 then 1 else 0) + (if y2 then 1 else 0)) % 2) :
    (if x1 == y1 then 0 else 1) + (if x2 == y2 then 0 else 1) = 1 := by
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp_all

/-- Exact check for any pair of vertices in a 1-cube or 2-cube face inside `{0,1}^n`:
    hamming distance equals parity mod 2 when distance <= 2. -/
def hdist {n : Nat} (u v : Fin n → Bool) : Nat :=
  let rec go : (k : Nat) → k ≤ n → Nat
    | 0, _ => 0
    | k + 1, hk => (if u ⟨k, hk⟩ == v ⟨k, hk⟩ then 0 else 1) + go k (by omega)
  go n (Nat.le_refl n)

def bparity {n : Nat} (u : Fin n → Bool) : Nat :=
  let rec go : (k : Nat) → k ≤ n → Nat
    | 0, _ => 0
    | k + 1, hk => (if u ⟨k, hk⟩ then 1 else 0) + go k (by omega)
  go n (Nat.le_refl n) % 2

private theorem hdist_parity_go {n : Nat} (u v : Fin n → Bool) :
    ∀ k (hk : k ≤ n),
      hdist.go u v k hk % 2 = (bparity.go u k hk + bparity.go v k hk) % 2
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := hdist_parity_go u v k (by omega)
    simp only [hdist.go, bparity.go]
    cases u ⟨k, hk⟩ <;> cases v ⟨k, hk⟩ <;> simp <;> omega

/-- General ALL-`n` parity theorem: for ANY two vertices `u, v ∈ {0,1}^n`,
    if they lie in a common face of dimension at most 2 (`hdist u v ≤ 2`) and
    have opposite coloring (`bparity u ≠ bparity v`), then `hdist u v = 1`
    (so they are adjacent in the cube graph `I_1^{⊗ n}`). -/
theorem cube_face_dim2_opposite_color_adj {n : Nat} (u v : Fin n → Bool)
    (hdim : hdist u v ≤ 2) (hcol : bparity u ≠ bparity v) :
    hdist u v = 1 := by
  have hp : hdist u v % 2 = (bparity.go u n (Nat.le_refl n) + bparity.go v n (Nat.le_refl n)) % 2 :=
    hdist_parity_go u v n (Nat.le_refl n)
  have hodd : hdist u v % 2 = 1 := by
    simp only [bparity] at hcol
    omega
  exact cube_dim_le_2_odd_diff_eq_1 (hdist u v) hdim hodd

/-- Exact grid-parity flip lemma: changing any single coordinate of an `Int` grid point
    by `±1` changes the parity of its coordinate sum. -/
theorem grid_parity_flip (s d : Int) (hd : d = 1 ∨ d = -1) :
    (s + d) % 2 ≠ s % 2 := by
  rcases hd with rfl | rfl <;> omega

end DiscreteHomotopyCore
