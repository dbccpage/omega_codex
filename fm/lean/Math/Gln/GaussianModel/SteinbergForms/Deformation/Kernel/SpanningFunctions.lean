import Gln.GaussianModel.SteinbergForms.Deformation.Chow.LowJets
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.LabelledFunctions

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Matrix IsUltrametricDist
open SteinbergRankThree (AdicField ordOp Ordinary Bop Spanned)
open scoped NNReal

attribute [-instance] NumberField.IsCMField.starRing

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P α ι : Type} [Leaf P] [Fintype ι] (J : Jets K P) {R : ℕ} {t t₀ u : ℝ}
  {A : σ → (P → Cl) → P → Cl} {z : P} {Λ Λ' : σ → Set (P → Cl)}

def below (R : ℕ) (t : ℝ) (i : σ) : Set (P → Cl) := {f | ∃ 𝕜, f ∈ Sec 𝕜 (region P R) fun _ => size t i}

def Reads (R : ℕ) (t : ℝ) (A : σ → (P → Cl) → P → Cl) (z : P) : Prop := ∀ u, ∀ᶠ i in σ.𝒰, ∀ f ∈ below R u i, ‖J.jet i z (A i f)‖₊ ≤ size (u + t) i

theorem reads_id (m : z ∈ region P R) : Reads J R (Fintype.card (Var P) * (R + 1)) (fun _ f => f) z := fun _ =>
  .of_forall fun _ _ ⟨_, h⟩ => (J.jet_le h m).trans_eq (size_add ..).symm

theorem eventually_reads (a : IsOper A) (z) : ∀ᶠ R in atTop, ∃ t, Reads J R t A z := by
  obtain ⟨S, m⟩ := exists_region z
  obtain ⟨⟨R, t, b⟩, 𝕜, l⟩ := And.intro (a.bound S) a.linear
  refine (eventually_ge_atTop R).mono fun _ le => ⟨t + Fintype.card (Var P) * (S + 1), fun u => ?_⟩
  filter_upwards [b, l, reads_id J m (u + t)] with i b l r f ⟨𝕜', h⟩
  rw [← add_assoc]
  exact r _ ⟨_, (l _ le_sup_left).isFn (h.1.mono le_sup_right), by simpa [size_add, mul_comm] using b _ (size u i) f ⟨h.1, fun z k => h.2 z (region_mono le k)⟩⟩

variable {J}

theorem impose {A : α → _} (a : ∀ j, IsOper (A j)) {y : α → P} {s : α → Bop K}
    (h : Spanned J.chart (fun i => (fun f j => J.jet i (y j) (A j i f)) '' Sec ⊥ (region P R) fun _ => size t₀ i) s) (e : ι → α)
    (r : ∀ j, ∃ t, Reads J R t (A (e j)) (y (e j))) (l : ∀ j, ‖s (e j)‖ ≤ (ℓ : ℝ) ^ t) {E : Coef → σ → Prop} (large : ∀ 𝕜, ∀ᶠ i in σ.𝒰, E 𝕜 i) :
    Spanned J.chart (fun i => (fun f j => J.jet i (y j) (A j i f)) ''
      {f | (∃ 𝕜, E 𝕜 i ∧ f ∈ Sec 𝕜 (region P R) fun _ => size t₀ i) ∧ ∀ j, ‖J.jet i (y (e j)) (A (e j) i f)‖₊ ≤ size t i}) s := fun F q o k => by
  have ex (j) : ∃ φ : ∀ i, (P → Cl) →ₗ[Cl] J.Idx i → Cl, ∀ᶠ 𝕜 in atTop, ∀ᶠ i in σ.𝒰, ∀ f, IsFn 𝕜 f → φ i f = J.jet i (y j) (A j i f) ∧ ∀ u, φ i f u ∈ 𝕜 := by
    obtain ⟨𝕜, lin⟩ := (a j).linear
    obtain ⟨B, e⟩ := (lin.mono fun i l => exists_linear (A := A j i) ((eventually_ge_atTop 𝕜).mono fun _ k f h =>
      ⟨fun _ => (l _ k).add h, fun _ c => (l _ k).smul c h⟩)).choice
    refine ⟨fun i => J.jetMap i (y j) ∘ₗ B i, ((eventually_ge_atTop 𝕜).and (Coef.eventually_has (y j))).mono fun _ c => (lin.and e).mono fun i ⟨l, e⟩ f h => ?_⟩
    have := (l _ c.1).isFn h
    rw [LinearMap.comp_apply, e _ f h, J.jetMap_eq this]; exact ⟨rfl, fun _ => this.coeff_mem c.2 _⟩
  choose φ eq using ex
  choose c r using r
  obtain ⟨𝕜, x, x', field⟩ := ((eventually_all.2 fun j => eq (e j)).and ((F.eventually_all.2 fun j _ => eq j).and
    (F.eventually_all.2 fun j h => (o j h).eventually_coef))).exists
  replace x := eventually_all.2 x
  replace x' := F.eventually_all.2 x'
  obtain ⟨p, D, o', H⟩ := exists_ordinary (t := t) (C := 1) (fun i => Sec 𝕜 (region P R) fun _ => size t₀ i) .univ (fun j => φ (e j))
    (fun i => ∑ j ∈ F, (q j i).mulVecLin ∘ₗ φ j i) <| by
      filter_upwards [k, x, x', eventually_all.2 fun j => r j t₀, F.eventually_all.2 field, large 𝕜] with i k x x' r field large
      refine ⟨Finset.univ.sup fun j => size (t₀ + c j) i, fun f m => ?_⟩
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, mulVecLin_apply, Finset.sum_apply]
      refine ⟨fun j h => ⟨(x j f m.1).2, (x j f m.1).1 ▸ Finset.le_sup_of_le h (r j f ⟨_, m⟩)⟩, fun u => sum_mem fun j h => sum_mem fun v _ =>
        mul_mem (field j h u v) ((x' j h f m.1).2 v), fun l => ?_⟩
      rw [Finset.sum_congr rfl fun j h => by rw [(x' j h f m.1).1]]
      exact k _ ⟨f, ⟨⟨_, large, m⟩, fun j => (x j f m.1).1 ▸ l j (by simp)⟩, rfl⟩
  have one := (h.comp (Sum.elim (Subtype.val : F → α) e) (.of_forall fun i _ => Set.mem_image_of_mem
    fun (v : α → J.Idx i → Cl) j => v (Sum.elim Subtype.val e j))).size_le (A := .univ) (t := 0) (q := Sum.elim (q ·) fun j i => -p j i)
    (by rintro (j | j) -; exacts [o _ j.2, (o' j).neg]) D <| by
      filter_upwards [H, x, x'] with i H x x'
      rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
      replace m := sec_enlarge m (bot_le (a := 𝕜))
      simpa [neg_mulVec, sub_eq_add_neg, ← F.sum_attach, fun j => (x j f m.1).1, fun j : F => (x' j j.2 f m.1).1] using H.2 f m
  have two : ‖∑ j, ordOp K J.chart (p j) * s (e j)‖ ≤ 1 := norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
    grw [norm_mul_le, l, SteinbergRankThree.norm_ordOp_le_of_mul (r := ℓ ^ (-t)) _ (by positivity) (D * ℓ)
      (H.mono fun i k u v => by rw [← size_eq_pow]; exact_mod_cast k.1 j u v), ← Real.rpow_add ell_pos_real]
    simp
  simpa [← F.sum_attach] using (norm_add_le_max _ _).trans (max_le (one.trans_eq (by simp)) two)

variable {s : J.Fun}

theorem spanned_app {A : α → _} (b : J.Bdd (R + 1) t s) (a : ∀ j, IsOper (A j)) (y : α → P) :
    Spanned J.chart (fun i => (fun f j => J.jet i (y j) (A j i f)) '' Sec ⊥ (region P R) fun _ => size t i) fun j => J.app (A j) s (y j) :=
  Spanned.comp (b.lies_app a) (fun j => (j, y j)) (.of_forall fun i => by rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩; exact ⟨f, m, rfl⟩)

theorem norm_le_of_spanned {φ : ∀ i, (P → Cl) → α → J.Idx i → Cl} {s : α → Bop K} (h : Spanned J.chart (fun i => φ i '' Λ i) s) (j)
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Λ i, ‖φ i f j‖₊ ≤ size u i) : ‖s j‖ ≤ (ℓ : ℝ) ^ u := by
  simpa [J.chart_one] using h.size_le (t := u) (A := {j}) (fun _ _ => .one) 1 (by simpa using l)

variable (J) in
def Among (Λ : σ → Set (P → Cl)) (s : J.Fun) : Prop := ∀ᶠ R in atTop, ∃ t, ∀ ⦃E : Coef → σ → Prop⦄, (∀ 𝕜, ∀ᶠ i in σ.𝒰, E 𝕜 i) →
  J.In (fun i => {f | ∃ 𝕜, E 𝕜 i ∧ f ∈ Sec 𝕜 (region P R) fun _ => size t i} ∩ Λ i) s

theorem Among.mono (h : Among J Λ s) (l : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → f ∈ Λ i → f ∈ Λ' i) : Among J Λ' s :=
  Eventually.mono h fun _ => .imp fun _ h _ e => (h e).mono (l.mono fun _ l f ⟨⟨_, a⟩, b⟩ => ⟨⟨_, a⟩, l _ f a.2.1 b⟩)

theorem among_of_le {A : ι → _} (a : ∀ j, IsOper (A j)) (l : ∀ j, ‖J.app (A j) s z‖ ≤ (ℓ : ℝ) ^ t) :
    Among J (fun i => {f | ∀ j, ‖J.jet i z (A j i f)‖₊ ≤ size t i}) s := (eventually_all.2 fun j => eventually_reads J (a j) z).mono fun R r =>
  (s.exists_bdd (R + 1)).imp fun t₀ b E e => by
    have o : ∀ j : ι ⊕ P, IsOper (j.elim A fun _ _ f => f) := Sum.rec a fun _ => .id
    convert (impose o (spanned_app b o (Sum.elim (fun _ => z) id)) .inl r l e).comp .inr (.of_forall fun i => Set.forall_mem_image.2
      fun f => Set.mem_image_of_mem fun f z => J.jet i z f) using 0
    simp only [Sum.elim_inr, Jets.app_id]; rfl

theorem Among.norm_le (h : Among J Λ s) (a : IsOper A) (l : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → f ∈ Λ i → ‖J.jet i z (A i f)‖₊ ≤ size u i) :
    ‖J.app A s z‖ ≤ (ℓ : ℝ) ^ u := by
  obtain ⟨R, k⟩ := J.exists_test a z
  obtain ⟨R', le, t, h⟩ := ((eventually_ge_atTop R).and h).exists
  obtain ⟨t', b⟩ := s.exists_bdd R
  obtain ⟨S, q, o, x, y⟩ := k (t ⊔ t' - u)
  have := (h (x · t)).size_le (t := u) (S := S) (fun y _ => o y) 1 <| by
    filter_upwards [l] with i l f ⟨⟨𝕜, x, m⟩, n⟩
    simpa using (nnnorm_add_le_max _ _).trans (max_le (l _ f m.1 n) ((nnnorm_neg _).trans_le ((x f ⟨m.1, fun z k => m.2 z (region_mono le k)⟩).trans
      (size_mono (by linarith [le_max_left t t'])))))
  simpa using (norm_add_le_max _ _).trans (max_le ((y s _ (b.mono le_rfl (le_max_right t t'))).trans_eq (by simp)) this)

theorem Among.push {Γ H : Type} [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H]
    {L : Label K P Γ H} {s} (h : Among L.toJets Λ s) (γ : Γ) (R) (l : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → f ∈ Λ i → ∀ g ∈ Integral ⊥ (region P R), (fun z => (g * f) (γ⁻¹ • z)) ∈ Λ' i) :
    Among L.toJets Λ' (L.push γ s) := .of_forall fun S => by
  have fn {𝕜} : IsFn 𝕜 fun z : P => γ⁻¹ • z := ((IsFoliation.leafAction (P := P) (Γ := Γ) H).1 γ⁻¹).mono bot_le
  obtain ⟨S', m⟩ := (fn (𝕜 := ⊥)).exists_mapsTo S
  obtain ⟨R', a, b, t, h⟩ := ((eventually_ge_atTop R).and ((eventually_ge_atTop S').and h)).exists
  refine ⟨t, fun E e => funext (L.push_apply γ s) ▸ ((L.lies γ R' (Λ := fun i => 
    {v | ∃ f ∈ {f | ∃ 𝕜, E 𝕜 i ∧ f ∈ Sec 𝕜 (region P R') fun _ => size t i} ∩ Λ i, ∃ g ∈ Integral ⊥ (region P R'), v = fun _ : Unit => g * f})
    (.of_forall ?_) ((h e).lies.mono (.of_forall fun i => Set.image_subset_iff.2 fun f k => ⟨f, k, 1, one_mem _, by simp⟩))).apply ()).mono (l.mono ?_)⟩
  · rintro i _ ⟨f, k, g, o, rfl⟩
    exact ⟨fun _ => k.1.imp fun _ h => (o.1.mono bot_le).mul h.2.1, fun g' p => ⟨f, k, _, mul_mem p o, by simp only [mul_assoc]⟩⟩
  · rintro i l _ ⟨_, ⟨_, ⟨f, ⟨⟨𝕜, e, k⟩, n⟩, g, o, rfl⟩, rfl⟩, rfl⟩
    refine ⟨⟨𝕜, e, ((o.1.mono bot_le).mul k.1).comp fn, fun z h => ?_⟩, l _ f k.1 n g ⟨o.1, fun z h => o.2 z (region_mono a h)⟩⟩
    simpa using mul_le_mul' (o.2 _ (region_mono b (m h))) (k.2 _ (region_mono b (m h)))

theorem exists_family (b : J.Bdd (R + 2) 0 s) (θ : ℝ) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → ∀ i, J.Idx i → P → Cl) (x : ι → Bop K) (𝕜 : Coef),
    (∀ j i v, g j i v ∈ Integral 𝕜 (region P (R + 1))) ∧ ∀ A y t, IsOper A → Reads J R t A y →
      ‖J.app A s y - ∑ j, (ordOp K J.chart fun i => .of fun u v => J.jet i y (A i (g j i v)) u) * x j‖ ≤ (ℓ : ℝ) ^ (-θ + t) := by
  obtain ⟨S, 𝕜, g, q, o, int, near⟩ := Length.exists_interpolation J R θ
  replace o (j k : S) := o.submatrix (fun _ => (j, ·)) fun _ => (k, ·)
  refine ⟨S, inferInstance, g, fun j => ∑ k : S, (ordOp K J.chart fun i => (q i).submatrix (j, ·) (k, ·)) * s k, 𝕜, int, fun A y t a r => ?_⟩
  obtain ⟨𝕜', ge, has, lin⟩ := ((eventually_ge_atTop 𝕜).and ((Coef.eventually_has y).and a.eventually_linear)).exists
  have ord (j) : Ordinary fun i => .of fun u v => J.jet i y (A i (g j i v)) u := .of_le (r := ℓ ^ (0 + t)) 𝕜' <| (lin.and (r 0)).mono fun i ⟨l, r⟩ u v =>
    ⟨((l _ le_rfl).isFn ((int j i v).1.mono ge)).coeff_mem has _, size_eq_pow _ i ▸ pi_nnnorm_le_iff.1
      (r _ ⟨_, (int j i v).1, fun z m => by simpa using (int j i v).2 z (region_mono R.le_succ m)⟩) u⟩
  convert norm_app_sub_le (y := y) b a (Subtype.val : S → P) .one (fun k => Ordinary.sum (s := .univ) fun j _ => (ord j).mul (o j k))
    (r := ℓ ^ (-θ + t)) (by positivity) ?_ using 2
  · simp only [J.chart_one, one_mul, SteinbergRankThree.ordOp_sum _ fun j _ => (ord j).mul (o j _), SteinbergRankThree.ordOp_mul _ (ord _) (o ..), Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  filter_upwards [lin, r (-θ), near] with i l r near f m
  obtain ⟨B, e⟩ := exists_linear (A := A i) ((eventually_ge_atTop 𝕜').mono fun _ k f h => ⟨fun _ => (l _ k).add h, fun _ c => (l _ k).smul c h⟩)
  replace e {f} (h : IsFn 𝕜 f) : J.jet i y (A i f) = J.jetMap i y (B f) := by rw [e _ f h, J.jet_eq ((l _ le_rfl).isFn (h.mono ge))]
  specialize near f ⟨m.1.mono bot_le, by simpa using m.2⟩
  rw [← size_eq_pow]; refine le_of_eq_of_le (congrArg _ ?_) (r _ ⟨_, near⟩)
  rw [e near.1, map_sub, map_sub, one_mulVec, e (m.1.mono bot_le)]; congr 1; ext u
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← e (int ..).1, sum_mulVec, ← mulVec_mulVec]
  rw [Finset.sum_comm, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, mul_comm]; rfl

end SteinbergForms.Deform
