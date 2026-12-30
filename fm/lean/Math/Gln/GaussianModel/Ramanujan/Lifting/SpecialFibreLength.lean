import Gln.GaussianModel.Ramanujan.Lifting.LiftsFromWeights
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Main
import Gln.GaussianModel.Ramanujan.Cycles.Tor.EulerCharacteristic

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety Function Finset GrMod Pairing

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {P : Variety k} {D : LenCat k}

theorem good_twist_elements {E : P.Sheaf D} {g a : P.G} (h : E.el.Good (a + g)) : (E.twist g).el.Good a := by
  let u : (E.twist g).el ⟶ E.el.twist g := descHom _ _ _ (fun a => E.of (FreydMitchellEmbedding D) (a + g)) (fun a b x d => E.of_act (a := a + g) (b := b + g) _ (by simpa))
    fun _ => E.of_mem _
  have e (a m) : u ((E.twist g).of _ a m) = E.of (FreydMitchellEmbedding D) (a + g) m := descHom_of ..
  refine (Mod.good_congr u ⟨(Mod.injective_iff u).2 fun a m d z => ?_, (Mod.surjective_iff u).2 fun a m d => ?_⟩).2 (Mod.good_twist.2 h)
  · obtain ⟨m, rfl⟩ := (mem_deg ..).1 d
    exact ((E.twist g).of_eq_zero _).2 ((E.of_eq_zero _).1 (e a m ▸ z))
  · obtain ⟨m, rfl⟩ := (E.mem_deg _).1 d
    exact ⟨_, e a m⟩

theorem exists_len {σ : Type} [Fintype σ] [LinearOrder σ] (s : σ → P.Form) (c : P.G → ℝ) (g : P.G) : ∃ w, ∀ {D : LenCat k} {E F : P.Sheaf D} (q : E ⟶ F) t,
    (∀ a, len (E.obj a) = c a * t) → (∀ p ≠ Fintype.card σ, E.el.KoszulExact s p g) →
    Presents q.el (Ideal.span (.range fun i => (s i).val) • ⊤) (g + ∑ i, (s i).deg) → len (F.obj (g + ∑ i, (s i).deg)) = w * t := by
  have key (p) (l : p ≤ Fintype.card σ) : ∃ w, ∀ {D : LenCat k} {E : P.Sheaf D} t, (∀ a, len (E.obj a) = c a * t) →
      (∀ p ≠ Fintype.card σ, E.el.KoszulExact s p g) → ∀ {Q} (f : koszul E s g p ⟶ Q),
      (∀ v, (FreydMitchellEmbedding D).map f v = 0 ↔ ∃ b, Koszul.d (fun i => (s i).val) b = (realises (FreydMitchellEmbedding D) E).cochain s g p v) → rank f = w * t := by
    induction p with
    | zero =>
      refine ⟨∑ T : {T : Finset σ // #T = 0}, c (g + ∑ i ∈ T.1, (s i).deg), fun {D E} t e _ _ f ker => ((mono_iff_rank f).1 ?_).trans (by simp [e, sum_mul])⟩
      refine (mono_iff_elements (FreydMitchellEmbedding D) f).2 ((injective_iff_map_eq_zero _).2 fun v z => (realises (FreydMitchellEmbedding D) E).cochain_injective ?_)
      obtain ⟨b, e⟩ := (ker v).1 z
      rw [map_zero, ← e]; exact Mod.Cochain.d_eq_zero (e ▸ (realises (FreydMitchellEmbedding D) E).cochain_iff.2 ⟨v, rfl⟩)
    | succ p ih =>
      obtain ⟨w, ih⟩ := ih (by omega)
      refine ⟨∑ T : {T : Finset σ // #T = p + 1}, c (g + ∑ i ∈ T.1, (s i).deg) - w, fun {D E} t e ex _ f ker => ?_⟩
      set r := realises (FreydMitchellEmbedding D) E
      have a := ih t e ex (koszulD E s g p) fun v => by
        rw [← map_eq_zero_iff _ r.cochain_injective, r.cochain_d]
        exact ⟨ex p (by omega) _ (by simpa only [zero_add] using r.cochain_iff.2 ⟨v, rfl⟩), fun ⟨_, e⟩ => e ▸ Koszul.d_d ..⟩
      have x : Exact ((FreydMitchellEmbedding D).map (koszulD E s g p)) ((FreydMitchellEmbedding D).map f) := exact_iff_function.2 fun v => (ker v).trans <| by
        refine ⟨fun ⟨b, e⟩ => ?_, fun ⟨u, e⟩ => ⟨_, e ▸ (r.cochain_d u).symm⟩⟩
        obtain ⟨b, h, e'⟩ := Mod.Cochain.exists_of_d (e ▸ r.cochain_iff.2 ⟨v, rfl⟩)
        obtain ⟨u, rfl⟩ := r.cochain_iff.1 h
        exact ⟨u, r.cochain_injective ((r.cochain_d u).trans (e'.trans e))⟩
      have b := (exact_iff_len (.mk (koszulD E s g p) f ((FreydMitchellEmbedding D).map_injective (by simpa using x.zero)))).1 ((FreydMitchellEmbedding D).reflects_exact_of_faithful _ x.2)
      simp only [len_biproduct, e, ← sum_mul] at b
      linarith
  refine (key _ le_rfl).imp fun w key D E F q t e ex pres => .trans (.symm <| (epi_iff_rank _).1 <| epi_comp' inferInstance <|
    (exact_of_presents pres).1) (key t e ex (biproduct.π _ ⟨univ, rfl⟩ ≫ q.app _) fun v => ?_)
  rw [(FreydMitchellEmbedding D).map_comp, ModuleCat.comp_apply, ← F.of_eq_zero, ← modMap_of, pres.ker _ (E.of_mem ..), ← Submodule.Quotient.mk_eq_zero]
  exact Mod.exact_fromKoszul (M := E.el) (s := s) fun T => E.of _ _ (sumEquiv _ _ v T)

variable {𝒜 : P.Alg} (c : Coords P)

theorem regular_congr {M N : P.Mod} (f : M ⟶ N) (inj : ∀ n : ℕ, ∀ m ∈ M.deg (n • c.S.deg), f m = 0 → m = 0)
    (onto : ∀ n : ℕ, ∀ m ∈ N.deg (n • c.S.deg), ∃ l, f l = m) : M.Regular c.S.deg 0 ↔ N.Regular c.S.deg 0 := by
  have e (n : ℕ) (T : Finset _) : 0 + n • c.S.deg + ∑ i ∈ T, (c.S.form i).deg = (n + #T) • c.S.deg := by simp [add_nsmul]
  simp only [Mod.regular_iff c.S c.polarises]
  exact forall₂_congr fun n _ => ⟨(·.map f (fun T _ => e n T ▸ inj _) fun T _ => e n T ▸ onto _), (·.of_hom f (fun T _ => e n T ▸ inj _) fun T _ => e n T ▸ onto _)⟩

theorem ShortOn.regular_iff {M N Q : GrMod 𝒜.deg D} {f : M ⟶ N} {g : N ⟶ Q} (s : ShortOn (.range fun n : ℕ => n • c.S.deg) f g)
    (h : (under Q).el.Regular c.S.deg 0) : (under M).el.Regular c.S.deg 0 ↔ (under N).el.Regular c.S.deg 0 := by
  have short (n : ℕ) := (s.short _ ⟨n, rfl⟩).map (FreydMitchellEmbedding D)
  have z (m) : (underMap g).el ((underMap f).el m) = 0 := by
    simpa only [modMap_comp, modMap_zero] using! congr(modMap (FreydMitchellEmbedding D) $(show underMap f ≫ underMap g = 0 from hom_ext (GrMod.congr_app s.zero ·:)) m)
  rw [← regular_congr c (Mod.incl _ (underMap g).el.hom.range) (fun _ _ _ e => Subtype.ext e) fun n m d => ?_] at h; swap
  · obtain ⟨m, rfl⟩ := (mem_deg ..).1 d
    obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (short n).epi m
    exact ⟨⟨_, _, modMap_of _ (underMap g) m⟩, rfl⟩
  have t := Tor.short_image (underMap g).el
  refine (regular_congr c (Mod.lift (underMap f).el (underMap g).el.hom.ker z) (fun n m d e => ?_) fun n ⟨m, e⟩ d => ?_).trans <| forall_congr' fun n =>
    ⟨(Mod.good₂ t.inj t.exact t.surj · (h n)), (Mod.good₁ t.inj t.exact t.surj · (h n))⟩
  · obtain ⟨m, rfl⟩ := (mem_deg ..).1 d
    exact (of_eq_zero ..).2 ((map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 (short n).mono)).1
      (((under N).of_eq_zero _).1 ((modMap_of _ (underMap f) m).symm.trans (congrArg Subtype.val e))))
  · obtain ⟨m, rfl⟩ := ((under N).mem_deg _ (m := m)).1 d
    obtain ⟨m, rfl⟩ := (exact_iff_function.1 (short n).exact m).1 (((under Q).of_eq_zero _).1 ((modMap_of _ (underMap g) m).symm.trans e))
    exact ⟨_, Subtype.ext (modMap_of _ (underMap f) m)⟩

variable [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  (O : π.Operators 𝒞) (p : ℕ) [Fact p.Prime] [CharP k p] {B : P.Params} {z : P.Point} (hz : z ∈ π.Z)

include p in
theorem exists_sections (reg : P.RegularSeq O.B (B.forms.map Form.val)) (perfect : (P.cut B.ideal).Perfect (cutSheaf B.ideal z)) :
    ∃ (box : Set P.G) (Z : Fin (c.r + 1) → ℝ), box.Finite ∧ ∀ φ, IsSmall φ → ∃ S : Sections k O.deg (eqns O.toAlg B),
      S.Δ = .range (fun n : ℕ => n • c.S.deg) ∧ S.box = box ∧ ∀ {D : LenCat k} {N : GrMod O.deg D} {g w},
      (∀ n : ℕ, (under N).el.Good (n • c.S.deg + g)) → (∀ v a b, (under N).act a b (B.eqn v) = 0) →
      (∀ {D' : LenCat k} {t} (F : LenFunctor k D D' t), c.cls O B.ideal hz ((N.twist g).map F.toFunctor) = t • w) →
      S.Weighs (N.twist g) (∑ n, Z n * len (N.obj (n.1 • c.S.deg + g)) + φ w) := by
  obtain ⟨b, Z, H⟩ := c.exists_sections (B := B) O hz p reg perfect
  refine ⟨_, Z, (Set.finite_Iic b).image (· • c.S.deg), fun φ small => ?_⟩
  choose D Φ add val short res using H φ small
  classical
  refine ⟨{
    Δ := .range fun n : ℕ => n • c.S.deg
    box := _
    box_le := Set.image_subset_range _ (.Iic b)
    Reg M := (under M).el.Regular c.S.deg 0
    ν {C} M := if h : _ then len ((Φ C).obj ⟨M, h⟩) else 0
    reg_map F := regular_map F.toFunctor c.polarises
    reg₀ {C M} z _ := by
      have zero (m : (under M).el) : m = 0 := by
        simpa using congr(modMap (FreydMitchellEmbedding C) $((isZero_iff (E := under M)).2 ((isZero_iff (E := M)).1 z) |>.eq_of_src (𝟙 _) 0) m)
      exact (Mod.good_of_null fun m => zero m ▸ zero_mem _).2 (eq_bot_iff.2 fun m _ => zero m)
    reg₁ s a b := (s.regular_iff c b).2 a
    reg₂ s a b := (s.regular_iff c b).1 a
    exists_functor C := ⟨D C, Φ C, add C, fun M => by rw [dite_eq_left M.2], short C, fun K z h => res C K z fun n l => h _ ⟨n, l, rfl⟩⟩ },
    rfl, rfl, fun {D N g w} good killed cls => ?_⟩
  have reg : (under (N.twist g)).el.Regular c.S.deg 0 := fun n => good_twist_elements (E := under N) (by rw [zero_add]; exact good n)
  have lies : LiesOn B.ideal (N.twist g) := liesOn_span (fun v => ⟨_, B.eqn_mem v⟩) fun v _ _ => killed v _ _
  have nil : Nil (eqns O.toAlg B) (N.twist g) := Set.forall_mem_range.2 fun v => Filter.eventually_atTop.2 ⟨1, fun | d + 1, _ => lies _ (by
    rw [pow_succ', Function.comp_apply, ← Algebra.smul_def]; exact Submodule.smul_mem_smul (Ideal.subset_span ⟨v, rfl⟩) trivial)⟩
  refine ⟨reg, nil, fun F => (dite_eq_left ⟨regular_map F.toFunctor c.polarises reg, nil.map _⟩).trans ((val _ _ fun x m a b => ?_).trans ?_)⟩
  · exact (F.congr_map (lies x m a b)).trans (F.map_zero ..)
  · simp only [cls, map_smul, smul_eq_mul, mul_add, mul_sum, len_obj F.toFunctor, mul_left_comm]

end RamanujanBound.Lift
