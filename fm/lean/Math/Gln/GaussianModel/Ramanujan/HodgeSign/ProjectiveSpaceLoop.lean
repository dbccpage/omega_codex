import Gln.GaussianModel.Ramanujan.HodgeSign.LoopInterval
import Gln.GaussianModel.Ramanujan.HodgeSign.Transversal
import Gln.GaussianModel.Ramanujan.HodgeSign.AdelicAction
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.SmoothComponents
import Gln.GaussianModel.Ramanujan.Tube.Main
import Gln.GaussianModel.Ramanujan.Tube.LocalFieldExists
import Gln.GaussianModel.Ramanujan.Lattice.Main

namespace RamanujanBound.Sign

open Function Filter Topology Variety Tube _root_.RamanujanBound.Lat
open scoped MatrixGroups

section

variable {F : Local} {n : ℕ} (Γ : Subgroup SL(n, F.K)) (k : Type) [Field k] [IsAlgClosed k] [Algebra F.𝔽 k]

def ends : SubMulAction Γ (Lat F.O F.K n) := ⟨{B | B.level = 1 ∨ B.level = n}, fun γ B h => by simpa [Subgroup.smul_def] using h⟩

def Adjacent (s t : ends Γ) : Prop := s ≠ t ∧ ∃ z : Pair F k n, z.LiesOnComponent₂ s ∧ z.LiesOnComponent₂ t

variable {Γ k}

theorem eq_of_level {s t : ends Γ} {z : Pair F k n} (a : z.LiesOnComponent₂ s) (b : z.LiesOnComponent₂ t) (e : s.1.level = t.1.level) : s = t := by
  have h := Pair.between_sup_inf.2 ⟨a, b⟩
  have up := h.level_le
  have low := h.le_level
  rw [← scale_sup, level_scale] at up
  obtain l | l := s.2
  · exact Subtype.ext ((eq_of_level_le (inf_le_left (b := t.1)) (by omega)).symm.trans (eq_of_level_le inf_le_right (by omega)))
  · exact Subtype.ext ((eq_of_level_le (le_sup_left (b := t.1)) (by omega)).trans (eq_of_level_le le_sup_right (by omega)).symm)

variable [h : IsSmallLattice Γ]

theorem not_finOrder {γ : Γ} (ne : γ ≠ 1) : ¬ IsOfFinOrder γ := fun fin => by
  have some : fin.finite_powers.toFinset.Nonempty := ⟨1, by simp⟩
  refine ne (Subtype.ext (h.small γ γ.2 (fin.finite_powers.toFinset.sup' some fun δ => δ.1 • std F.O F.K n) ((scale_anti (a := 0) (by simp)).trans ?_)))
  rw [scale_zero]
  refine Finset.sup'_le _ _ fun δ m => ?_
  have := Finset.le_sup' (s := fin.finite_powers.toFinset) (fun δ => δ.1 • std F.O F.K n) (b := γ⁻¹ * δ) (by
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, fin.mem_powers_iff_mem_zpowers] at m ⊢
    exact mul_mem (inv_mem (Subgroup.mem_zpowers γ)) m)
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul] using (sl_smul_le (γ := γ.1)).2 this

theorem exists_ne_one (two : 2 ≤ n) : ∃ γ : Γ, γ ≠ 1 := by
  by_contra! one
  obtain ⟨S, h⟩ := h.cocompact 0
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' two
  obtain ⟨a, b, l, e⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem (f := fun a : ℤ => Lat.diag F.O F.K (Pi.single 0 a - Pi.single 1 a)) fun a => by
    obtain ⟨γ, m, h⟩ := h (Lat.diag F.O F.K (Pi.single 0 a - Pi.single 1 a)) (by simp [level_diag])
    rwa [show γ = 1 from congrArg Subtype.val (one ⟨γ, m⟩), one_smul] at h
  exact l.not_ge (by simpa using diag_le_diag.1 e.le 0)

variable (Γ k) in
theorem nonempty_loop (two : 2 ≤ n) : Nonempty (Loop Γ (Adjacent Γ k)) := by
  refine exists_loop (fun ⟨ne, z, a, b⟩ => ⟨ne.symm, z, b, a⟩)
    (fun γ s t ⟨ne, z, a, b⟩ => ⟨by simpa, γ.1 • z, Pair.on_smul.2 a, Pair.on_smul.2 b⟩) (fun γ s i l w => ?_) ?_
  · have (i : ℕ) (t) (w : Steps (Adjacent Γ k) i s t) : s.1.scale i ≤ t := by
      induction i generalizing t with
      | zero => cases w; simp
      | succ i ih =>
        obtain ⟨u, w, -, z, a, b⟩ := w
        exact le_trans (by simpa [scale_scale] using (scale_le_scale (a := 1)).2 (ih u w)) (a.scale_le b)
    exact Subtype.ext (h.small γ γ.2 s ((scale_anti (by omega)).trans (this i _ w)))
  · obtain ⟨γ, ne⟩ := exists_ne_one (Γ := Γ) two
    let s (A : Lat F.O F.K n) (l : A.level = 0) : ends Γ := ⟨A.scale (-1), .inr (by simp [level_scale, l])⟩
    have step {s t : ends Γ} {z : Pair F k n} (a : z.LiesOnComponent₂ s) (b : z.LiesOnComponent₂ t) : Relation.ReflTransGen (Adjacent Γ k) s t := by
      obtain rfl | ne := eq_or_ne s t
      exacts [.refl, .single ⟨ne, z, a, b⟩]
    have top {A B : Lat F.O F.K n} (l : A ≤ B) a b : (Pair.rational k l a b).LiesOnComponent₂ B ∧ (Pair.rational k l a b).LiesOnComponent₂ (s A a) := by
      have := scale_le_of_succ l (by omega)
      exact ⟨Pair.between_rational.2 ⟨this, le_rfl⟩, Pair.between_rational.2 ⟨by simp [s, scale_scale], scale_le_iff.1 this⟩⟩
    refine ⟨γ, ne, s (std F.O F.K n) level_std, ?_⟩
    convert zigzag (P := fun A => ∀ l, Relation.ReflTransGen (Adjacent Γ k) (s _ level_std) (s A l)) (A := std F.O F.K n) (B := γ.1 • std F.O F.K n)
      (by simp) (fun _ => .refl) (fun A B A' l l' a _ b ih a' => ?_) (by simp)
    · exact Subtype.ext sl_smul_scale
    · rw [level_sl_smul, level_std] at a b
      exact ((ih a).trans (step (t := ⟨B, .inl b⟩) (top l a b).2 (top l a b).1)).trans (step (top l' a' b).1 (top l' a' b).2)

end

variable {𝔖 : Setup} {Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K)} [IsSmallLattice Γ] (C : 𝔖.Carrier Γ)

theorem window (s : ends Γ) : (s.1.scale 1).Window s := by
  obtain l | l := s.2 <;> exact ⟨scale_le_self, le_rfl, by rw [level_scale]; omega, by omega⟩

theorem dim_end (s : ends Γ) : (C.generic (s.1.scale 1) s).dim = 𝔖.m := by
  have := C.dim_generic (window s)
  rw [level_scale] at this; omega

theorem meet_ends {s t : ends Γ} (ne : s ≠ t) {z : Pair 𝔖.F 𝔖.k (𝔖.m + 1)} (a : z.LiesOnComponent₂ s) (b : z.LiesOnComponent₂ t) : ∃ y : C.X.Point, y.dim = 0 ∧
    (∀ x γ, (x, γ) ∈ (C.unif.component s).pts → (x, γ) ∈ (C.unif.component t).pts → y = x) ∧ (C.X.cut y.ideal).SmoothAlong ⊥ ∧
      ∀ a ∈ y.ideal, ∃ b ∉ y.ideal, b * a ∈ (C.generic (s.1.scale 1) s).ideal ⊔ (C.generic (t.1.scale 1) t).ideal := by
  have h := Pair.between_sup_inf.2 ⟨a, b⟩
  rw [← scale_sup] at h
  have w : ((s.1 ⊔ t).scale 1).Window (s.1 ⊓ t) := ⟨h.le, scale_le_scale.2 inf_le_sup, h.level_le, h.le_level⟩
  have dim : (C.generic ((s.1 ⊔ t).scale 1) (s.1 ⊓ t)).dim = 0 := by
    have e := C.dim_generic w
    rw [level_scale] at e
    have := mt (eq_of_level a b) ne
    have := level_sup_add_inf s.1 t
    have := level_mono (inf_le_left (a := s.1) (b := t))
    have := level_mono (inf_le_right (a := s.1) (b := t))
    obtain l | l := s.2 <;> obtain l' | l' := t.2 <;> omega
  refine ⟨_, dim, fun x γ m m' => Point.eq_of_dim_le ((C.generic_le_iff w).2 ?_) (by simp [dim]), C.smooth_generic w, C.meet_reduced w le_rfl⟩
  rw [← C.unif.base_piece w.scale, scale_sup, ← C.unif.piece_inf le_rfl le_rfl]
  exact ⟨γ, m, m'⟩

theorem exists_sheets [IsGround 𝔖.k] (pos : 0 < 𝔖.m) : ∃ (E : Sheets C.unif.cover (Adjacent Γ 𝔖.k)) (_ : Fintype (Set.range E.pt)),
    Nonempty (BlowUp (Subtype.val : Set.range E.pt → _)) := by
  let pt (s : ends Γ) := C.generic (s.1.scale 1) s
  have le (s : ends Γ) (y) : pt s ≤ y ↔ ∃ γ, (y, γ) ∈ (C.unif.component s).pts :=
    (C.generic_le_iff (window s)).trans (by rw [← C.unif.base_piece le_rfl]; rfl)
  choose lift hl using fun s => (le s _).1 le_rfl
  have smul (γ : Γ) (s : ends Γ) {y δ} (m : (y, δ) ∈ (C.unif.component s).pts) : (y, γ * δ) ∈ (C.unif.component (γ • s : ends Γ)).pts := by
    rw [show (γ • s).1 = γ.1 • s.1 from rfl, ← C.unif.smul_component]; simpa
  have pt_smul (γ : Γ) (s) : pt (γ • s) = pt s :=
    ((le _ _).2 ⟨_, smul γ s (hl s)⟩).antisymm ((le _ _).2 ⟨_, inv_smul_smul γ s ▸ smul γ⁻¹ _ (hl (γ • s))⟩)
  have lift_smul (γ : Γ) (s) : lift (γ • s) = γ * lift s := Covering.Piece.unique _ (hl _) (pt_smul γ s ▸ smul γ s (hl s))
  have fin : (Set.range pt).Finite := by
    obtain ⟨S, h⟩ := Pair.exists_components 𝔖.k Γ
    refine (S.finite_toSet.image fun B => C.generic (B.scale 1) B).subset (Set.range_subset_iff.2 fun s => ?_)
    obtain ⟨z, a⟩ := Pair.exists_between 𝔖.k (window s).le (window s).low (window s).high
    obtain ⟨γ, g, m⟩ := h z s a
    exact ⟨_, m, pt_smul ⟨γ, g⟩ s⟩
  have := fin.fintype
  have along : ∀ i : Set.range pt, C.X.SmoothAlong i.1.ideal := Set.forall_subtype_range_iff.2 fun s y l =>
    C.isCarrier.smooth y (mem_zeros_of_le (Covering.Piece.mem_Z _ (hl s)) l)
  refine ⟨⟨pt, lift, fun s => Covering.Piece.mem_Z _ (hl s), pt_smul, lift_smul, fun s t => ⟨fun ⟨y, a, b, e⟩ => ?_, ?_⟩, ?_⟩, this,
    (crossing_of_transversal along (Set.forall_subtype_range_iff.2 fun s => C.smooth_generic (window s)) ?_).nonempty_blowUp along ?_⟩
  · obtain ⟨-, _, a⟩ := Covering.Piece.spec _ (hl s) a
    obtain ⟨-, _, b⟩ := Covering.Piece.spec _ (hl t) b
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at e
    exact or_iff_not_imp_left.2 fun ne => ⟨ne, _, a, by rw [e]; exact b⟩
  · rintro (rfl | ⟨-, z, a, b⟩)
    · exact ⟨_, le_rfl, le_rfl, by simp⟩
    rw [← C.unif.mem_component] at a b
    have l := (le s _).2 ⟨_, a⟩
    have l' := (le t _).2 ⟨_, b⟩
    refine ⟨_, l, l', ?_⟩
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, Covering.Piece.unique _ (Covering.Piece.spec _ (hl s) l) a,
      Covering.Piece.unique _ (Covering.Piece.spec _ (hl t) l') b]
  · rintro s t ⟨ne, z, a, b⟩ e
    obtain ⟨y, dim, unique, -⟩ := meet_ends C ne a b
    have m : (pt s, lift t) ∈ (C.unif.component t).pts := e ▸ hl t
    have : lift t = lift s := by
      obtain ⟨-, _, a'⟩ := hl s
      obtain ⟨-, _, b'⟩ := m
      exact mul_inv_eq_one.1 (Subtype.ext (Pair.eq_one_of_on (lift t * (lift s)⁻¹).2 a b a' (by simpa [mul_smul] using b')))
    exact pos.ne' ((dim_end C s).symm.trans ((congrArg Point.dim (unique _ _ (hl s) (this ▸ m))).symm.trans dim))
  · intro y max i j ne li lj
    obtain ⟨z, rfl, -⟩ := C.unif.exists_lift (mem_zeros_of_le (by obtain ⟨_, s, rfl⟩ := i; exact Covering.Piece.mem_Z _ (hl s)) li) max 1
    have through : ∀ i : Set.range pt, i ≤ C.unif.pt z → ∃ s : ends Γ, z.LiesOnComponent₂ s ∧ ⟨_, s, rfl⟩ = i := Set.forall_subtype_range_iff.2 fun s l => by
      obtain ⟨γ, a⟩ := (C.unif.pt_mem_image le_rfl).1 ((C.generic_le_iff (window s)).1 l)
      refine ⟨γ⁻¹ • s, ?_, Subtype.ext (pt_smul γ⁻¹ s)⟩
      exact (Pair.smul_on (γ := γ.1)).1 a
    obtain ⟨s, a, rfl⟩ := through i li
    obtain ⟨t, b, rfl⟩ := through j lj
    have ne : s ≠ t := by rintro rfl; exact ne rfl
    obtain ⟨y, -, unique, rest⟩ := meet_ends C ne a b
    obtain rfl := unique _ _ (C.unif.mem_component.2 a) (C.unif.mem_component.2 b)
    refine ⟨fun i l => ?_, by simp only [pt, dim_end, C.dim_eq, two_mul], rest⟩
    obtain ⟨u, c, rfl⟩ := through i l
    have := mt (eq_of_level a b) ne
    obtain e | e : u.1.level = s.1.level ∨ u.1.level = t.1.level := by
      obtain l | l := s.2 <;> obtain l' | l' := t.2 <;> obtain l'' | l'' := u.2 <;> omega
    exacts [.inl (by rw [eq_of_level c a e]), .inr (by rw [eq_of_level c b e])]
  · rintro ⟨_, s, rfl⟩ e
    have := Point.dim_anti (e.trans_le bot_le : _ ≤ C.X.generic.ideal)
    rw [dim_generic, C.dim_eq, dim_end] at this; omega

theorem exists_interval (k : Type) [Field k] [IsGround k] (p : ℕ) [CharP k p] [Fact p.Prime] : ∃ x : ℝ, ∀ᶠ y in 𝓝 x, IsNumber k y := by
  obtain ⟨F, rfl, two⟩ := Local.exists_two_le p
  obtain ⟨_⟩ := F.nonempty_algebra k
  suffices ∀ (𝔖 : Setup) [IsGround 𝔖.k] [CharP 𝔖.k 𝔖.F.p], 2 ≤ 𝔖.m → ∃ x : ℝ, ∀ᶠ y in 𝓝 x, IsNumber 𝔖.k y from this ⟨F, k, 2, two⟩ le_rfl
  intro 𝔖 _ _ two
  have := locallyFinite 𝔖.k 𝔖.F.p
  obtain ⟨Γ, fg, alg, _⟩ := exists_smallLattice 𝔖.F (𝔖.m + 1)
  have := (Group.fg_iff_subgroup_fg Γ).2 fg
  have : Countable Γ := by
    obtain ⟨S, fin, φ, onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.1 this
    have := fin.to_subtype
    exact onto.countable
  obtain ⟨C⟩ := 𝔖.nonempty_carrier Γ two
  obtain ⟨L⟩ := nonempty_loop Γ 𝔖.k (by omega)
  obtain ⟨E, _, ⟨B⟩⟩ := exists_sheets C (by omega)
  have free := not_finOrder L.ne_one
  have : CharZero 𝔖.F.K := charZero_of_injective_algebraMap (IsFractionRing.injective 𝔖.F.O _)
  obtain ⟨Ω, _, _, μ, _, _, _, waves⟩ := Labels.exists_tuning (Matrix.SpecialLinearGroup.toGL.comp Γ.subtype)
    (fun γ i j => (IsFractionRing.isAlgebraic_iff ℤ ℚ _).1 (alg γ γ.2 i j)) (γ := L.γ⁻¹) (by
      rwa [Injective.isOfFinOrder_iff (f := Matrix.SpecialLinearGroup.toGL.comp Γ.subtype)
        (Matrix.SpecialLinearGroup.toGL_injective.comp Γ.subtype_injective), isOfFinOrder_inv_iff])
  have : C.unif.cover.Smooth := ⟨C.isCarrier.smooth⟩
  have := Covering.isLamination_of_adelic 𝔖.F.p C.unif.cover (borel μ) fun _ => id
  exact E.exists_interval L free (a := 2 * 𝔖.m - 2) (by rw [C.dim_eq]; omega) (borel μ) B fun θ h => exists_eigenvector_mean_ne_zero μ (waves θ h)

end RamanujanBound.Sign
