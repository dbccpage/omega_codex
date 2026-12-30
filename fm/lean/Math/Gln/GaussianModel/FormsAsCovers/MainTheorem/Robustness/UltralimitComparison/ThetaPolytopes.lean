import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.AlmostEveryModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ThetaPolytopes

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Blur.True Filter Model.Over Diagonal.True Counted
open Grand.Variety (emb late)
open scoped Grand.Volume Pointwise
variable {P P' ι : Type} {d : ℕ} [Meets d P] [Divisors P'] {W : Counted P} {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))}
  {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {h : W.Has 𝓖.factor} (Θ : Polytopes.Thetas n) (E : h.Embedding M (Θ.γ 0))

theorem exists_factor_hom {A B C : Type} [OpField A] [OpField B] [OpField C] (f : A →ₒ C) (g : B →ₒ C) (h : ∀ a, ∃ b, g b = f a) : ∃ k : A →ₒ B, ∀ a, g (k a) = f a := by
  choose k e using h
  obtain ⟨ψ, eq⟩ := exists_opHom (s := .univ) (.mk' ⟨⟨k, g.injective (by simp [e])⟩, fun _ _ => g.injective (by simp [e])⟩ fun _ _ => g.injective (by simp [e]))
    (top_unique fun _ _ => subset_field _ trivial) fun _ _ _ => g.injective (show g (k _) = g (_ • k _) by simp [e])
  exact ⟨ψ, eq ▸ e⟩

theorem eventually_scalar (ψ) : ∀ᶠ A in W.models, ∀ X : A.Places P', X.model.self.embed (W.x ψ) ∈ X.model.self.secs (X.val · ψ) := (W.eventually_mem ψ).mono fun A k X => by
  obtain ⟨i, m⟩ := k.exists
  exact ⟨_, mem_of_chart (Y := X.model.self) (n := i) (Q := fun G => G ⟨ψ, m⟩) (by fun_prop) ((X.model.self.variety i).unit_mem fun _ => le_rfl),
    congrArg X.model.self.embed ((A.piece i).x ⟨ψ, m⟩)⟩

set_option maxHeartbeats 800000 in
theorem eventually_holds (all : ⋃ j, Θ.Φ j = ↑V ∩ thetas n) : ∀ᶠ A in W.models, ∀ (X : A.Places P') (c : P' → Chain n), (∀ p ψ, X.val p (h.exp ψ) = -(c p).val ψ) →
    letI f := X.model.self.embed.comp E.hom; Generates (Θ.Q c) f ∧ ∀ Z : Widths X.model, Z.Covers (Legs 𝓖) f → Θ.Q c ≤ Z.W → Z.Holds f M.X.tower (Θ.Q c) := by
  have := M.countable
  filter_upwards [eventually_pads (P' := P') E, eventually_countable_forall.2 fun v => eventually_scalar (P' := P') (h.exp (E.exp v))] with A pads mem X c val
  have scalar (a : ℚ) {v : V} (m : v.1 ∈ thetas n) : X.model.self.embed.comp E.hom (M.x (a • v)) ∈ X.model.self.secs ((a : ℝ) • fun p => (c p).G (Θ.γ 0) - (c p).G v.1) := by
    refine Set.mem_of_eq_of_mem (congrArg X.model.self.embed (E.hom_x _)) (IsCleared.sections_le_of_le (fun p => le_of_eq ?_) (mem _ X))
    simp only [map_rat_smul, val, E.val _ v (m.2.1.trans m.2.2.symm), m.2.1, one_mul, neg_sub, Rat.smul_def]; rfl
  replace pads := pads X
  generalize X.model.self.embed.comp E.hom = f at *
  refine ⟨fun j a ε pa pε => ?_, fun Z base le => ⟨base, Θ.Q_nonneg c, Θ.Q_mono c, le, fun {a s} p mem => ?_, pads Z base⟩⟩; swap
  · obtain ⟨_, ⟨v, m, rfl⟩, rfl⟩ := (M.scalars p.le).subset mem
    obtain ⟨i, k⟩ := Set.mem_iUnion.1 (all.ge ⟨v.2, m⟩)
    exact (eventually_ge_atTop i).mono fun j l => IsCleared.sections_le_of_le (smul_le_smul_of_nonneg_left (Polytopes.le_hull (Θ.finite j) (Θ.mono l k) _) (by positivity)) (scalar a m)
  obtain ⟨k, key⟩ := exists_monomials (Y := X.model.self) (fun v p => X.val p (h.exp (E.exp v))) (fun _ => Divisors.unit_mem (X.unit _))
    ((Θ.finite j).preimage Subtype.val_injective.injOn).toFinset
  have value {v : V} (m : v.1 ∈ Θ.Φ j) (p) : X.val p (h.exp (E.exp v)) = (c p).G (Θ.γ 0) - (c p).G v.1 := by
    replace m := Θ.subset j m; simp only [val, E.val _ v (m.2.1.trans m.2.2.symm), m.2.1, one_mul, neg_sub]
  have inV {φ} (m : φ ∈ Θ.Φ j) : φ ∈ V := (all.le (Set.mem_iUnion.2 ⟨j, m⟩)).1
  rw [show span₀ _ _ = Θ.Q c j from eq_of_forall_ge_iff fun D => (Finset.fold_op_rel_iff_and (r := (· ≥ ·)) (by simp)).trans ⟨fun k p =>
    let ⟨φ, m, e⟩ := Polytopes.exists_vertex (c := c) (Θ.finite j) (Θ.nonempty j) (Θ.γ 0) p; (e.symm.trans (value (v := ⟨φ, inV m⟩) m p).symm).trans_le (k.2 _ (by simpa) p),
    fun l => ⟨(Θ.Q_nonneg c j).trans l, fun v m p => (value (by simpa using m) p).trans_le ((Polytopes.le_hull (Θ.finite j) (by simpa using m) _ p).trans (l p))⟩⟩] at key
  obtain ⟨N, small, pos⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (k * a : ℝ)).eventually_le_const pε).and (eventually_gt_atTop 0)).exists
  let S := M.x '' ((a / N) • Subtype.val ⁻¹' Θ.Φ j)
  have unit {v : V} (m : v.1 ∈ Θ.Φ j) : ∃ s ∈ f '' S, ∃ b ∈ X.model.self.secs (-((a / N : ℝ) • fun p => X.val p (h.exp (E.exp v)))), s * b = 1 :=
    ⟨_, ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩, _, by simpa only [value m, Rat.cast_neg, Rat.cast_div, Rat.cast_natCast, neg_smul] using scalar (-(a / N)) (Θ.subset j m),
      by rw [← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel]; simp⟩
  have origin := Θ.mono j.zero_le Θ.origin
  replace key := key (a / N) (by positivity) (f '' S) (by simpa [value (v := ⟨_, inV origin⟩) origin, ← Pi.zero_def] using unit (v := ⟨_, inV origin⟩) origin)
    (fun v m => unit (by simpa using m)) N 0 (Divisors.unit_mem (zero_mem _))
  rw [add_zero, add_zero, mul_div_cancel₀ _ (by positivity), ← Set.image_pow, iSup_image, ← mul_div_assoc] at key
  have powers (i : ℕ) : (S ^ (i + 1)).Finite ∧ S ^ (i + 1) ⊆ M.x '' (((i + 1 : ℕ) * (a / N)) • Subtype.val ⁻¹' thetas n) := by
    have one : S.Finite ∧ _ := ⟨((Θ.finite j).preimage Subtype.val_injective.injOn).smul_set.image _,
      Set.image_mono (f := M.x) (Set.smul_set_mono (a := a / N) (Set.preimage_mono (f := Subtype.val) (Θ.subset j)))⟩
    induction i with
    | zero => simpa only [zero_add, pow_one, Nat.cast_one, one_mul] using one
    | succ i k =>
      rw [pow_succ, Nat.cast_succ, add_one_mul, Convex.add_smul (s := Subtype.val ⁻¹' _) (convex_thetas.linear_preimage V.subtype) (by positivity) (by positivity)]
      refine ⟨k.1.mul one.1, (Set.mul_subset_mul k.2 one.2).trans ?_⟩
      rintro _ ⟨_, ⟨u, x, rfl⟩, _, ⟨v, y, rfl⟩, rfl⟩; exact ⟨_, Set.add_mem_add x y, M.x.map_add_eq_mul u v⟩
  obtain ⟨fin, sub⟩ := Nat.sub_add_cancel pos ▸ powers (N - 1)
  rw [mul_div_cancel₀ _ (by positivity)] at sub
  exact ⟨_, sub.trans (M.scalars pa.le).ge, fin, key.trans (iSup₂_mono fun _ _ => Submodule.map_mono (IsCleared.sections_le_of_le (smul_le_smul_of_nonneg_right small (Θ.Q_nonneg c j))))⟩

theorem eventually_inside [Fintype ι] {H : W.Fibres 𝓖 ι} {o : ι} (same : h.hom = .ofFEmb (H.emb o)) (apart : ∀ ψ φ, H.hom.exp φ = h.exp ψ → ψ = 0) (C : H.base.Small) :
    ∀ᶠ A in W.models, ∀ (X : A.Places P') (good : IsGood P' H C A) (S : Split H C A), ∃ I : Inside (good.fibred X S).toFibration M.X, I.hom = E.hom := by
  have := M.countable
  refine (eventually_countable_forall.2 fun v => W.eventually_mem (h.exp (E.exp v))).mono fun A mem X good S => ?_
  have old (a) : E.hom (emb (Legs 𝓖) M.X.F a) = emb _ W.F (OpHom.ofFEmb ((H.emb o).comp (ground 𝓖).k.incl) a) := by
    rw [← M.adjoins.tower, E.hom_emb, same, OpHom.ofFEmb_comp]; rfl
  obtain ⟨legs, a⟩ := exists_factor_hom (E.hom.comp (emb (Legs 𝓖) M.X.F)) (emb (C.Field H.hom) W.F) fun a =>
    let ⟨b, e⟩ := range_mono (H.legs o) ⟨a, rfl⟩; ⟨_, (C.emb_compatibility _ b).trans ((congrArg _ e).trans (old a).symm)⟩
  obtain ⟨small, b⟩ := exists_factor_hom (emb W.K W.F) (E.hom.comp (emb (Legs 𝓖) M.X.F)) fun a =>
    (range_mono (W.k.range_incl.trans_le (H.const o)) ⟨a, rfl⟩).imp fun b e => (old b).trans ((congrArg _ e).trans (W.scalars.adjoins.1 a))
  refine ⟨⟨E.hom, legs, small, (a · |>.symm), fun c => (emb (C.Field H.hom) W.F).injective ((a _).trans ((b c).trans (C.tower _ c).symm)),
    (pad_graded M).mono fun i k t _ => pad_hull E S same ((injective_iff_map_eq_zero (S.π.comp (h.exp.comp E.exp))).2 fun v e => ?_) (M.X.tower.finite t i) (k t)⟩, rfl⟩
  obtain ⟨φ, -, k⟩ := S.sub _ _ (mem v).exists.choose_spec
  rw [show S.π (h.exp (E.exp v)) = 0 from e, map_zero, sub_zero] at k
  exact (map_eq_zero_iff _ E.injective).1 (apart _ φ k)

end FormsAsCovers.Summit.Robustness.Bridge
