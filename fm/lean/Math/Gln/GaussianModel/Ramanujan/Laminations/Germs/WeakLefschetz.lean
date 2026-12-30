import Gln.GaussianModel.Ramanujan.Laminations.Germs.Restriction
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Coefficients
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

namespace RamanujanBound.Variety.Covering

open TensorProduct

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ : Type} [Group Γ] {C : X.Covering Γ}

theorem exists_descent {M : X.Mod} (flat : X.FlatOn C.Z M) {g φ} (hφ : φ ∈ C.formal M g) (inv : ∀ γ, C.shift γ φ = φ) :
    ∃ F ∈ M.formalDeg C.I g, ∀ (s : X.Form) m, s.val • F = X.toFormal M C.I m → s.val • φ = C.toGerms (M.proj (s.deg + g) m) := by
  have eq x n γ δ : φ x n γ = φ x n δ := by simpa using congr($(inv (γ * δ⁻¹)) x n δ)
  let D : X.Covering Γ := ⟨C.I, fun _ _ => 1, by simp⟩
  let T : D.Piece := ⟨{p | p.1 ∈ C.Z ∧ p.2 = 1}, And.left, by convert isClosed_zeros C.I using 1; ext; simp,
    fun h l => ⟨mem_zeros_of_le h.1 l, (mul_one _).trans h.2⟩, fun a b => a.2.trans b.2.symm⟩
  have base (n : ℕ) : X.zeros (C.I ^ n) ⊆ T.base := fun x h => ⟨1, x.isPrime.le_of_pow_le h, rfl⟩
  have f : φ ∈ D.formal M g := fun y n _ => let ⟨s, hs, m, hm, e⟩ := hφ y n 1
    ⟨s, hs, m, hm, fun x z l i h δ _ => (congrArg (s.val • ·) (eq x i δ (C.move x y)⁻¹)).trans (e x z l i h _ (inv_mul_cancel _))⟩
  have res n {a m} := smul_res_eq_iff (C := D) (a := a) (m := m) flat (base n) f
  obtain ⟨F, hF⟩ := exists_formal (I := C.I) (fun n a m => a • φ - D.toGerms m ∈ D.vanish M T (C.I ^ n))
    (fun n x _ => let ⟨s, hs, m, _, v⟩ := exists_numerator_at (C := D) flat (base n) f x; ⟨_, hs, m, v⟩) fun n n' a b m m' l v w x _ => by
      have : D.toGerms (b • m - a • m') ∈ D.vanish M T (C.I ^ n) := by
        convert sub_mem (Submodule.smul_mem _ a (vanish_mono le_rfl (Ideal.pow_le_pow_right l) w)) (Submodule.smul_mem _ b v) using 1
        rw [map_sub, map_smul, map_smul]; module
      obtain ⟨s, hs, e⟩ := mem_torsion_iff_forms.1 ((toGerms_mem_vanish_iff (base n)).1 this) x
      exact ⟨_, hs, (Submodule.Quotient.mk_eq_zero _).1 e⟩
  have val n : F.1 n = T.res (C.I ^ n) φ := H_eq_of_forms fun x =>
    let ⟨s, hs, m, _, v⟩ := exists_numerator_at (C := D) flat (base n) f x; ⟨s, hs, Eq.trans (hF n _ m v) ((res n).2 v).symm⟩
  refine ⟨F, fun n => val n ▸ res_mem (C := D) flat (base n) f, fun s m e => germs_ext fun x z n γ => ?_⟩
  have v := numerator_proj (C := D) flat (base n) f s.mem ((res n (m := m)).1 (val n ▸ congr(($e).1 n)))
  exact (congrArg (s.val • ·) (eq x n γ 1)).trans
    (sub_eq_zero.1 ((Submodule.smul_le (I := C.I ^ n) (P := (⊥ : Submodule X.A (x.Germ (C.I ^ n) ⊗[X.A] M)))).2
      (fun _ h w _ => Point.smul_germ h w) (mem_vanish.1 v x 1 ⟨z, rfl⟩ n)))

theorem exists_rational (w : X.WeakLefschetz₃ C.I) (g : X.G) {x : X.Point} (z : x ∈ C.Z) : ∃ s : X.Form, s.val ∉ x.ideal ∧
    ∀ (V : Type) [AddCommGroup V] [Module k V], ∀ φ ∈ C.formal (X.const V) g, (∀ γ, C.shift γ φ = φ) →
      ∃ m ∈ X.constDeg V (s.deg + g), s.val • φ = C.toGerms m := by
  classical
  refine (w.out g x z).imp fun s h => ⟨h.1, fun V _ _ φ hφ inv => ?_⟩
  set B := X.constBasis V
  have this i : ∃ a : X.deg (s.deg + g), s.val • C.mapGerms (B.coord i) φ = C.toGerms a.1 := by
    obtain ⟨F, hF, e⟩ := exists_descent flatOn_of_flat (mapGerms_hom_mem (M := X.const V) (N := X.O) ⟨B.coord i, coord_mem i⟩ hφ)
      fun γ => by rw [shift_mapGerms, inv]
    obtain ⟨m, q⟩ := h.2 F hF
    exact ⟨⟨_, X.O.proj_mem _ m⟩, e s m q⟩
  choose a ha using this
  let K (F : Finset (Module.Basis.ofVectorSpaceIndex k V)) : Submodule k (X.deg (s.deg + g)) := .span k (a '' (↑F)ᶜ)
  obtain ⟨_, ⟨F, rfl⟩, min⟩ := (wellFounded_lt (α := Submodule k (X.deg (s.deg + g)))).has_min (.range K) ⟨_, ∅, rfl⟩
  have zero (i) (hi : i ∉ F) : C.toGerms (a i).1 = 0 := by
    funext y n γ
    let G := ((B.baseChange (y.Germ (C.I ^ n))).repr (φ y n γ)).support
    have l : K (F ∪ G) ≤ K F := Submodule.span_mono (Set.image_mono (by simp))
    refine (Submodule.span_le (p := ((C.germ y n γ ∘ₗ C.toGerms).restrictScalars k ∘ₗ (X.deg _).subtype).ker)).2 ?_
      ((eq_of_le_of_not_lt l (min _ ⟨_, rfl⟩)).ge (Submodule.subset_span ⟨i, hi, rfl⟩))
    rintro _ ⟨j, hj, rfl⟩
    refine congr($(ha j) y n γ).symm.trans (smul_eq_zero_of_right s.val ((lTensor_coord_eq_zero B _ j).2 ?_))
    exact Finsupp.notMem_support_iff.1 fun h => hj (Finset.mem_union_right _ h)
  refine ⟨∑ i ∈ F, (a i).1 • B i, sum_mem fun i _ => smul_constBasis_mem (a i).2 i, ?_⟩
  have this i : C.mapGerms (B.coord i) (s.val • φ - C.toGerms (∑ i ∈ F, (a i).1 • B i)) = 0 := by
    rw [map_sub, map_smul, ha, mapGerms_toGerms]
    by_cases hi : i ∈ F <;> simp [Finsupp.single_apply, hi, zero]
  rw [← sub_eq_zero]
  funext y n γ
  exact (B.baseChange (y.Germ (C.I ^ n))).forall_coord_eq_zero_iff.1 fun i => (lTensor_coord_eq_zero B _ i).1 congr($(this i) y n γ)

theorem toGerms_eq_zero [h : X.Integral] (z : C.Z.Nonempty) {V : Type} [AddCommGroup V] [Module k V] {m : X.A ⊗[k] V} :
    C.toGerms m = 0 ↔ m ∈ (X.torsion X.A • ⊤ : Submodule X.A _) := by
  constructor
  · obtain ⟨⟨x, z⟩, η, l⟩ := And.intro z h.out
    refine fun e => mem_smul_of_coord fun i => l ?_
    have e : C.toGerms ((X.constBasis V).coord i m) = 0 := by rw [← mapGerms_toGerms, e, map_zero]
    generalize (X.constBasis V).coord i m = a at e
    have : algebraMap X.A x.Ring a ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal x.Ring ^ n := Ideal.mem_iInf.2 fun n => by
      obtain ⟨s, hs, m⟩ := Point.one_tmul_eq_zero.1 congr($e x n 1)
      rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl]
      exact ⟨_, hs, Ideal.pow_right_mono z n ((Ideal.mul_top _).le m)⟩
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top] at this
    obtain ⟨b, q⟩ := (IsLocalization.map_eq_zero_iff x.ideal.primeCompl x.Ring a).1 this
    refine (η.isPrime.mem_or_mem_of_mul_eq_zero q).resolve_left fun m => ?_
    obtain ⟨s, hs, q⟩ := mem_torsion_iff_forms.1 (l m) x
    exact (x.isPrime.mem_or_mem_of_mul_eq_zero q).elim hs b.2
  · refine fun e => (Submodule.smul_le (P := C.toGerms.ker)).2 (fun a t m _ => ?_) e
    funext x n γ
    exact Point.one_tmul_eq_zero.2 ((mem_torsion_iff_forms.1 t x).imp fun s q => ⟨q.1, by rw [← smul_assoc, q.2]; simp⟩)

end RamanujanBound.Variety.Covering
