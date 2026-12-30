import Gln.GaussianModel.SteinbergForms.Minors.Cocycle.TropicalCocycles

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergForms.Lam Finset Polynomial Filter
open SteinbergForms.Hs (pt over_pt normStabiliser)
open scoped NNReal MatrixGroups Matrix

def Pos.corner {J T : Type} [Fintype T] [DecidableEq T] (v : J → T) : Pos J T := fun j => .vertex (v j)

theorem Pos.face_corner {J T : Type} [Fintype T] [DecidableEq T] (v : J → T) : (corner v).face = hull [v] := by
  ext; simp [corner, face, hull, eq_comm (a := v _)]

variable [SteinbergRankThree.Datum] {m : ℕ} {J : Type} (e : Bool → J) (h k : Bool → SL(m + 1, ℚ_[ℓ])) (p q : Pos J (Fin (m + 1))) (v : J → Fin (m + 1))

def ends (s : Bool) : Hs m := h s • pt (p (e s))

@[simp] theorem ends_smul (γ : SL(m + 1, ℚ_[ℓ])) (s) : ends e (γ • h) p s = γ • ends e h p s := mul_smul ..

theorem spread_ends (s) : spread (ends e h p s) (ends e h q s) ≤ ℓ := by
  simpa [ends] using spread_le_of_mem_chamber (over_pt _).mem_chamber (over_pt _).mem_chamber

def sideAt (s : Bool) (p : Pos J (Fin (m + 1))) : ℝ := lb (side (ends e h p true) (ends e h p false) s lastRow)

def rootAt (i : Fin (m + 1)) (p : Pos J (Fin (m + 1))) : ℝ := lb (root (joint (ends e h p true) (ends e h p false)) i)

def ratioAt : ℝ≥0 := ratio (ends e h p true) (ends e h p false)

theorem ratioAt_le : ratioAt e h p ≤ ℓ ^ 4 * ratioAt e h q := ratio_near (spread_ends ..) (spread_ends ..)

def cutoff : ℝ := if ratioAt e h (.corner v) ≤ ℓ ^ 12 then 1 else 0

def choices : Finset (Flags m) := flags (ends e h (.corner v) true) (ends e h (.corner v) false)

def node (c : (J → Fin (m + 1)) × Flags m) : Node (affine J (Fin (m + 1))) :=
  ⟨fun s => sideAt e (c.2.rep s • h) s p, fun s => unitAt (e s) (c.2.rep s * h s), cutoff e h c.1 • ∏ i, (X - C (rootAt e (c.2.rep false • h) i p))⟩

def diagonal (l : List (J → Fin (m + 1))) : Forms m J := average (choices e h) l fun k => Node.formula (affineOne _ _) (k.map (node e h p))

def Mesh.Fits (M : Mesh J (Fin (m + 1))) : Prop := ∀ h : Bool → SL(m + 1, ℚ_[ℓ]), (∀ p s, ends e h p s ∈ region _ (reach m + 1)) →
  (∀ s, sideAt e h s ∈ M.linear) ∧ ∀ i, rootAt e h i ∈ M.linear

def SameAt : Prop := ∀ s, spread (ends e h p s) (ends e k p s) = 1

variable {e h k p q v} {M : Mesh J (Fin (m + 1))} {c : Flags m}

namespace SameAt
variable (t : SameAt e h k p)
include t

theorem smul (γ : SL(m + 1, ℚ_[ℓ])) : SameAt e (γ • h) (γ • k) p := fun s => by simpa using t s

theorem side (s) : sideAt e h s p = sideAt e k s p := by rw [sideAt, side_congr (size_congr (t _)) (size_congr (t _)), sideAt]

theorem root (i) : rootAt e h i p = rootAt e k i p := by rw [rootAt, joint_congr (size_congr (t _)) (size_congr (t _)), rootAt]

theorem ratio : ratioAt e h p = ratioAt e k p := ratio_congr (t _) (t _)

end SameAt

theorem sameAt_mul (t : ∀ s, k s ∈ normStabiliser (region (Hs m) 1)) (p) : SameAt e (h * k) h p := fun s => by
  simpa [ends, mul_smul] using t s _ (over_pt _).mem_region

variable (m e) in
theorem eventually_fits : ∀ᶠ M in fineTriangulations J (Fin (m + 1)), M.Fits e := by
  obtain ⟨S, c, mem⟩ := exists_isCompact (m := m) (reach m + 1)
  have t (h : Bool → SL(m + 1, ℚ_[ℓ])) (s) : Tame (coords J _) (ends e h · s) := (tame_pt _).smul (h s).toGL
  refine ((Set.Finite.pi' fun _ : Bool => finite_cosets (SteinbergForms.Hs.isOpen_fixer (R := 1) le_rfl) c).eventually_all.2 fun q _ =>
    have t := t fun s => (q s).out
    (eventually_all.2 fun s => ((t true).side (t false) s lastRow_ne_zero).2.linear).and
      (eventually_all.2 fun i => ((t true).root (t false) i).2.linear)).mono fun M l h r => ?_
  choose k eq using fun s => QuotientGroup.mk_out_eq_mul (normStabiliser (region (Hs m) 1)) (h s)
  have := l (h ·) fun s => ⟨_, mem _ _ (region_mono (by omega) (over_pt _).mem_region) (r (.corner 0) s), rfl⟩
  have same := sameAt_mul (e := e) (h := h) fun s => (k s).2
  simp only [eq] at this
  exact ⟨fun s => (funext fun p => (same p).side s) ▸ this.1 s, fun i => (funext fun p => (same p).root i) ▸ this.2 i⟩

theorem ends_mem_region (g : c ∈ choices e h v) (t p s) : ends e (c.rep t • h) p s ∈ region _ (reach m + 1) := by
  rw [ends_smul]; exact region_near (spread_ends e h (.corner v) p s) (by cases s <;> simp [(mem_flags.1 g).mem])

theorem node_congr {d : Flags m} (t : ∀ s p, SameAt e (c.rep s • h) (d.rep s • k) p) : node e h p (v, c) = node e k p (v, d) := by
  have r (p) : ratioAt e h p = ratioAt e k p := by simpa [ratioAt] using (t true p).ratio
  simp only [node, cutoff, r, (t _ _).side, (t _ _).root]
  congr 1; ext s q; exact congr(lb ($(size_congr (t s q s)) _))

theorem diagonal_congr (t : ∀ p, SameAt e h k p) : diagonal e h = diagonal e k := funext₂ fun _ _ =>
  average_congr _ (.refl _) (fun _ _ _ => by rw [choices, flags_congr (t _ _) (t _ _)]; rfl) fun _ _ _ _ => node_congr fun _ p => (t p).smul _

theorem diagonal_smul (γ : SL(m + 1, ℚ_[ℓ])) : diagonal e (γ • h) = diagonal e h := funext₂ fun _ _ => .symm <|
  average_congr _ (MulAction.toPerm γ) (by simp [choices, smul_mem_flags]) fun _ _ c g => node_congr fun t p s => by
    rw [spread_comm]; simpa using c.spread_rep γ (by simpa using ends_mem_region g t p s)

theorem cutoff_eq_zero (far : ℓ ^ 16 < ratioAt e h p) (v) : cutoff e h v = 0 :=
  ite_eq_right_iff.2 fun l => (far.not_ge (by grw [ratioAt_le e h p (.corner v), l, ← pow_add])).elim

theorem diagonal_eq_zero (far : ℓ ^ 16 < ratioAt e h p) : diagonal e h = 0 :=
  funext₂ fun _ _ => average_mem (V := ⊥) fun _ _ _ => Node.formula_zero _ (List.forall_mem_map.2 (by simp [node, cutoff_eq_zero far]))

theorem diagonal_single : diagonal e h p [v] = algebraMap ℝ _ (cutoff e h v * ((#(choices e h v) : ℝ)⁻¹ *
    ∑ c ∈ choices e h v, ∏ i : Fin m, (sideAt e (c.rep true • h) true p - rootAt e (c.rep false • h) i.castSucc p))) := by
  rw [diagonal, average_cons, mul_left_comm, mul_sum, map_mul, map_sum, Algebra.smul_def]
  refine congrArg _ (sum_congr rfl fun c g => .trans (Node.formula_single _
    (q := cutoff e h v • ∏ i : Fin m, (X - C (rootAt e (c.rep false • h) i.castSucc p))) ?_) (by simp [node, eval_prod]))
  have : rootAt e (c.rep false • h) (.last m) p = sideAt e (c.rep false • h) false p := by
    simp [rootAt, sideAt, root_last, side, (mem_flags.1 g).joint_false (spread_ends e h _ p _) (spread_ends e h _ p _)]
  simp [node, Fin.prod_univ_castSucc, this, mul_comm]

theorem exists_unitAt_corner (j α) : ∃ n : ℤ, (unitAt j α).1 (.corner v) = n + (m + 1 : ℝ)⁻¹ * (v j).1 := by
  obtain ⟨c, e⟩ := (SteinbergForms.Hs.isVertex_corner (v j)).exists_nnnorm (lastRow ᵥ* α.1)
  refine (exists_int_logb c).imp fun n f => (congrArg lb (size_smul α (Hs.corner (v j)) _)).trans ?_
  rw [lb_size _ (vecMul_ne_zero lastRow_ne_zero α), SteinbergForms.Hs.canon_corner, ← NNReal.rpow_natCast, lb_rpow, ← f]; exact congr(lb $e + _)

variable [NeZero m] (ne : e true ≠ e false) (fits : M.Fits e)
include ne fits

theorem node_poly {I : Type} [Finite I] {v : I → _} {c : I → Flags m} (g : ∀ i, c i ∈ choices e h (v i)) (l : List I) :
    (fun p => Node.formula (affineOne _ _) (l.map fun i => node e h p (v i, c i))) ∈ M.poly _ (m + 1 - l.length) := by
  have move (σ τ : SL(m + 1, ℚ_[ℓ])) (y z a) : joint (σ • y) (σ • z) a = joint (τ • y) (τ • z) (a ᵥ* (σ * τ⁻¹).1) := by
    rw [← joint_smul]; simp [mul_smul]
  refine Mesh.poly_mono (formula_poly (u := fun i s => sideAt e ((c i).rep s • h) s) (L := fun i => rootAt e ((c i).rep false • h))
    (fun i s => (fits _ (ends_mem_region (g i) s)).1 s) (fun i => (fits _ (ends_mem_region (g i) _)).2) (fun i j s => funext fun p => ?_) (fun i j p => ?_)
    (or_iff_not_imp_left.2 fun n => ?_) l) (by simp)
  · cases s <;> simp [sideAt, side, capped, div_eq_mul_inv, lb_mul (size_pos _ lastRow_ne_zero) (inv_pos.2 (show 0 < _ ⊓ _ from capped_pos _ _)), mul_smul] <;> rfl
  · simp only [rootAt, ends_smul]
    obtain ⟨π, k⟩ := (isNorm_joint' ..).exists_perm _ (isNorm_joint' ..) (move ((c i).rep false) ((c j).rep false) (ends e h p true) (ends e h p false))
    exact ⟨π.symm, π.surjective.forall.2 fun i => (k i).elim fun _ e => by simpa using exists_int_lb ((isNorm_joint' ..).root_pos _) e⟩
  have far (p) : ℓ ^ 8 ≤ ratioAt e h p := le_of_not_ge fun l => n fun i => ite_eq_left_iff.2 fun k => (k (by grw [ratioAt_le e h _ p, l, ← pow_add])).elim
  refine ⟨fun i j s p => ?_, fun i j => ?_⟩
  · simp only [rootAt, sideAt, ends_smul]
    refine ((isNorm_joint' ..).exists_eq_mul (lastRow ᵥ* ((c i).rep s * ((c j).rep false)⁻¹).1)).imp fun _ ⟨_, k⟩ =>
      exists_int_lb (side_pos _ _ _ lastRow_ne_zero) (.trans ?_ k)
    rw [← move, (mem_flags.1 (g i)).joint_eq (spread_ends e h _ p _) (spread_ends e h _ p _) (far _)]
  generalize (c i).rep true = σ, (c j).rep false = τ
  have k : sideAt e (σ • h) true - sideAt e (τ • h) false = (unitAt (e true) (σ * h true) - (4 : ℝ) • affineOne _ _ - unitAt (e false) (τ * h false)).1 := by
    ext p
    have : capped (ends e (σ • h) p true) (ends e (σ • h) p false) = ℓ ^ (4 : ℝ) := by
      simpa [capped] using! (pow_le_pow_right₀ one_lt_ell.le (by omega : 4 ≤ 8)).trans (far p)
    simp only [Pi.sub_apply, sideAt, side, cond, this, div_eq_mul_inv, ← NNReal.rpow_neg, lb_mul (size_pos _ lastRow_ne_zero) (NNReal.rpow_pos ell_pos), lb_rpow]
    simp [ends, sub_eq_add_neg]
  classical
  let w : J → Fin (m + 1) := Pi.single (e true) (.last m)
  refine ⟨k ▸ Subtype.prop _, .corner w, fun n eq => ?_⟩
  obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (exists_unitAt_corner (v := w) (e true) (σ * h true)) (exists_unitAt_corner (v := w) (e false) (τ * h false))
  replace eq := eq.trans (congrFun k _)
  simp [-unitAt_coe, p, q] at eq; simp [w, ne.symm] at eq
  have l : 0 < (m + 1 : ℝ)⁻¹ * m ∧ (m + 1 : ℝ)⁻¹ * m < 1 := ⟨by have := NeZero.pos m; positivity, (inv_mul_lt_one₀ (by positivity)).2 (by simp)⟩
  have : 0 < n + 4 + b - a ∧ n + 4 + b - a < 1 := by rify; constructor <;> linarith [l.1, l.2]
  omega

theorem isClass_diagonal (h : Bool → SL(m + 1, ℚ_[ℓ])) : IsClass M id m fun δ => diagonal e fun s => h s * (δ (e s))⁻¹ where
  poly δ l := average_mem_fun fun k n g => by
    have := k.finite_toSet.to_subtype
    simpa [← n] using node_poly ne fits (I := {c | c ∈ k}) (fun c => g c c.2) k.attach
  closed δ p := by
    generalize (fun s => h s * (δ (e s))⁻¹) = h
    by_cases! l : ∀ p, ratioAt e h p ≤ ℓ ^ 16
    · refine average_closed (fun v => flags_nonempty (l _)) (Node.formula_closed (fun c d s => ?_) rfl)
      cases s <;> simp [node, sideAt, side, capped, div_eq_mul_inv, lb_mul (size_pos _ lastRow_ne_zero) (inv_pos.2 (show 0 < _ ⊓ _ from capped_pos _ _)), mul_smul] <;> rfl
    · rw [diagonal_eq_zero l.choose_spec]; exact zero_mem _
  glued p l s := by
    let n (δ : J → SL(m + 1, ℚ_[ℓ])) (c : _ × Flags m) : Node _ := ⟨(node e h p c).u, fun s => unitAt (e s) (c.2.rep s * h s * (δ (e s))⁻¹), (node e h p c).q⟩
    have mem (k : List _) : (fun δ => Node.formula (affineOne _ _) (k.map (n δ))) ∈ unitForms m J :=
      Node.formula_mem (du := fun c δ => (n δ c).du) (ι_mem_unitForms (m := m) (J := J) (.inl rfl))
        (fun c d s => ι_mem_unitForms (.inr ⟨e s, d.2.rep s * h s, c.2.rep s * h s, rfl⟩)) (node e h p · |>.u) (node e h p · |>.q) k
    refine ⟨_, average_mem_fun (S := choices e h) (l := l) (V := (unitForms m J).toSubmodule)
      (z := fun δ k => Node.formula (affineOne _ _) (k.map (n δ))) fun k _ _ => mem k, fun δ _ t => ?_⟩
    have same {q : Pos J _} (f : q.face ⊆ p.face ∪ hull l) : SameAt e (fun s => h s * (δ (e s))⁻¹) h q := fun s => by
      simpa [ends, mul_smul] using spread_of_faceStabiliser (faceStabiliser_anti f (inv_mem t)) (e s)
    have k {v} (m : v ∈ l) := @same (.corner v) (Pos.face_corner v ▸ Set.subset_union_of_subset_right (hull_mono (by simpa)) _)
    replace same := (same Set.subset_union_left).smul
    exact average_congr _ (.refl _) (fun _ m _ => by rw [choices, flags_congr (k m _) (k m _)]; rfl) fun v m c _ => by
      simp [n, node, cutoff, (k m).ratio, (same _).side, (same _).root, mul_assoc]

end SteinbergForms.Minors
