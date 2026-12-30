import Gln.GaussianModel.RankTwo.MainComponent.Local.NewtonInterpolation
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ChangeOfBasis
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {N N' E : K.Sub Unit} {A : P → K.Sub Unit} {R : K.Sub (Unit ⊕ Unit)} {S : Set Site}

theorem sub_inf_sup_of_apart {Y Z : K.Mod Unit} (y : Apart (sub E) Y := by sites) (z : Apart (sub E) Z := by sites) : sub E ⊓ (Y ⊔ Z) = sub E ⊓ Y ⊔ sub E ⊓ Z := by
  rw [← lat_mul, mul_sup_eq, lat_mul, lat_mul]

theorem Grid.lies_van_of_on {Ω} (C : Grid K P Ω) (a : ∀ z, On S (A z)) (ω s t θ) : Lies (S ∪ C.sites) (C.van A ω s t θ) :=
  Class.finsetInf _ fun r _ => Class.finsetInf _ fun c _ => Class.sup _ (lies_ball ..) (lies_sub.2 (Class.sup _ (On.inr ((C.cone ω).on_ker r c)) (On.inl (a _))))

variable (ι) in
private theorem exists_iso_pow (h : GraphIso R ⊥ N ⊥ N') : ∃ R', GraphIso R' ⊥ (N.pow ι) ⊥ (N'.pow ι) ∧ ∀ A : K.Sub Unit, R'.relImage (A.pow ι) ≤ (R.relImage A).pow ι := by
  obtain ⟨R', e⟩ : ∃ R' : K.Sub (ι ⊕ ι), ∀ x y, R'.Rel x y ↔ ∀ i, R.Rel (fun _ => x i) fun _ => y i :=
    ⟨inter fun i : ι => R.comap (.pull (Sum.map (fun _ => i) fun _ => i)), fun x y => by
      simp only [Lin.Sub.Rel, mem_inter, Lin.Sub.mem_comap]; congr! 2; ext (_ | _) <;> simp⟩
  refine ⟨R', ⟨?_, ?_, ?_, ?_⟩, fun A y m => ?_⟩
  · ext x; simp only [mem_map_fst, mem_pow, h.mem_source, e, Classical.skolem]
    exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨y, h⟩ => ⟨(y · ()), h⟩⟩
  · rw [← relPreimage_bot]; ext; simp only [mem_relPreimage, Lin.Sub.mem_bot, exists_eq_left, e, Pi.zero_apply, ← Pi.zero_def, ← h.mem_kernel]; simp [funext_iff]
  · ext x; simp only [mem_map_snd, mem_pow, h.mem_target, e, Classical.skolem]
    exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨y, h⟩ => ⟨(y · ()), h⟩⟩
  · rw [← relImage_bot]; ext; simp only [mem_relImage, Lin.Sub.mem_bot, exists_eq_left, e, Pi.zero_apply, ← Pi.zero_def, ← h.mem_slack]; simp [funext_iff]
  · simp only [mem_relImage, mem_pow, e] at m ⊢; exact m.elim fun _ h i => ⟨_, h.1 i, h.2 i⟩

theorem Grid.len_pow_le {Ω} (C : Grid K P Ω) (b : Basis (lat (N'.pow ι)) N) (o : On C.sitesᶜ b.rel) {B : P → K.Sub Unit}
    (a : ∀ z, A z ≤ b.rel.relPreimage ((B z).pow ι)) (ω s t Θ) : Nat.card ι * ValuedField.len (lat N') (C.van B ω s t Θ) ≤ ValuedField.len (lat N) (C.van A ω s t Θ) := by
  have n : On C.sitesᶜ N := b.source ▸ Class.map _ o
  have i := b.iso
  rw [core_eq_bot (lat_within_ball _ 0)] at i
  rw [← len_pow _ _ C.within_van, ← lat_pow, ← len_inf_of_le (lat_le_sub N), ← b.len_up (lat_le_sub N) (C.within_van.inf (lat_le_sub N).within), b.up_lat]
  refine len_mono_right _ (fun x m => mem_pow.2 fun j => ?_) (by simpa only [b.up_lat] using b.up_within (C.within_van.inf (lat_le_sub N).within))
  refine mem_finsetInf.2 fun r hr => mem_finsetInf.2 fun c hc => mem_pow.1 ((?_ : b.up _ ≤ _) m) j
  have := (C.cone ω).on_ker r c
  grw [C.van_le hr hc, a, inf_comm, Hom.map_sup, ← sup_assoc, ← inf_sup_assoc_of_le _ (sub.mono (b.relPreimage_le _)), sub_inf_sup_of_apart,
    b.up_sup (by simp), b.up_sup inf_le_left, inf_le_right (b := ball Θ), ← Hom.map_inf, b.up_sub, ← pow_unit ((C.cone ω).ker r c), relImage_inf_pow i (by sites),
    ← b.down_sub, b.up_down, b.up_ball, twist_lat, core_eq_bot (lat_within_ball _ 0)]
  simp only [Lax.map_bot, sup_bot_eq, Hom.map_sup, Hom.map_inf, Lax.map_pow, pow_sup, ball_pow, pow_unit, ← sup_assoc]
  gcongr <;> simp

theorem Grids.exists_iso_of_spectator {w : Weight P} (G : Grids K w) (h : GraphIso R ⊥ (N ⊓ E) ⊥ N') (p : 0 < rk E) (c : S.Countable) (o : On S N)
    (a : ∀ z, On S (A z)) (e : On Sᶜ E) : ∃ R', GraphIso R' ⊥ N ⊥ N ∧ ∀ᶠ C in G.filter, ∀ ω s t Θ,
      len (lat N') (C.van (fun z => R.relImage (A z)) ω s t Θ) ≤ rk E * len (lat N) (C.van (fun z => R'.relImage (A z)) ω s t Θ) := by
  obtain ⟨n, l⟩ := exists_nat_ge (1 / rk E)
  have pos : (0 : ℝ) < n := l.trans_lt' (by positivity)
  obtain ⟨T, cT, _, _⟩ := Site.exists_large ((eventually_on R).and (eventually_on E))
  have : On T N' := h.target ▸ by sites
  obtain ⟨Q, -, q, r⟩ := (const_isRich (K := K)).ample.exists_rk (t := (n * rk E)⁻¹) (c.union cT) (by positivity) (inv_le_one_of_one_le₀ ((div_le_iff₀ p).1 l))
  have size : rk N' = rk N * rk E := by rw [← Indep.rk_inf (by sites)]; simpa using h.rk_sub.symm
  obtain ⟨b, off⟩ := exists_basis_off (E := (⊤ : K.Sub Unit)) (M := lat ((E ⊓ Q).pow (Fin n))) (A := S)
    (by rw [freeRk_lat, rk_pow, Indep.rk_inf (by sites), r]; simp; field_simp) c (by sites) (by sites)
  obtain ⟨b'⟩ := nonempty_basis (E := N) (M := lat ((N' ⊓ Q).pow (Fin n))) (by rw [freeRk_lat, rk_pow, Indep.rk_inf (by sites), r, size]; simp; field_simp)
  have i := b.iso; have i' := b'.iso.symm
  rw [core_eq_bot (lat_within_ball _ 0), span_lat] at i i'
  obtain ⟨R', j, k⟩ := exists_iso_pow (Fin n) (graphIso_inf_pow h (Z := Q) (by sites))
  have i₁ := graphIso_inf_pow i (Z := N) (by sites)
  simp only [pow_unit] at j i₁
  rw [top_inf_eq, ← pow_inf, inf_comm _ N, ← inf_assoc] at i₁
  refine ⟨_, graphIso_trans (graphIso_trans i₁ j) i', ?_⟩
  obtain ⟨U, u, _, _⟩ := Site.exists_large ((eventually_on b'.rel).and (eventually_on Q))
  filter_upwards [G.off u] with C d ω s t Θ
  have := C.lies_van_of_on (S := S ∪ T) (A := fun z => R.relImage (A z)) (fun z => by sites [a z]) ω s t Θ
  grw [← C.len_pow_le b' (by sites) (B := fun z => R.relImage (A z)) fun z => ?_]
  · rw [← lat_inf_sub, ← pow_unit (sub Q), Hall.len_inf_pow _ _ C.within_van, r, Nat.card_fin]; apply le_of_eq; field_simp
  rw [relImage_relComp, relImage_relComp, relImage_relSymm]; gcongr
  grw [inf_le_left, ← top_inf_eq (A z), ← pow_unit (A z), relImage_inf_pow i (by sites [a z]), inf_le_right (b := (A z).pow (Fin n)), k, inf_le_left]; simp

end RankTwoForms.Component
