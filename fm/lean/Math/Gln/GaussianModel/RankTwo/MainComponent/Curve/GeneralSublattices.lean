import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Exponent

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (g : Weight P) (A : P → K.Sub Unit) [HasLim A] [g.IsMeanExchangeable A] {M Y Z : K.Mod Unit} {E G : K.Sub Unit}
  {k t θ ε : ℝ}

theorem fib_down_eq_reduction_of_kernel_expr (b : Basis Y E) (Z : K.Mod Unit) : HasLim (fun z => fib (b.down (Z ⊔ sub (A z)))) ∧ g.IsMeanExchangeable fun z => fib (b.down (Z ⊔ sub (A z))) := by
  obtain ⟨R, rfl⟩ := exists_image Z
  let Q (z) : K.Sub (Unit ⊕ Unit) := (R.prod b.rel ⊓ (A z).comap (.pull (.inr ∘ .inr) - .pull (.inl ∘ .inr))).map (.pull (Sum.map .inl .inl))
  have e (z) : b.down ((sub R).relImage (ball 0) ⊔ sub (A z)) = (sub (Q z)).relImage (ball 0) := by
    ext x
    simp only [Basis.down, mem_relPreimage, mem_relImage, Lin.Sub.mem_sup, Q, Hom.map_map, Hom.map_inf, Hom.map_comap, Lax.map_prod, Lin.Sub.Rel, Lin.Sub.mem_map]
    constructor
    · rintro ⟨_, ⟨y, ⟨u, i, r⟩, a, h, rfl⟩, s⟩
      refine ⟨u, i, Sum.elim (Sum.elim u y) (Sum.elim x (y + a)), ?_, by ext (_ | _) <;> simp⟩
      simpa [Pi.sub_def] using And.intro (And.intro r s) h
    · rintro ⟨u, i, v, h, e⟩
      obtain ⟨u', y, x', y', rfl⟩ : ∃ u y x y', v = Sum.elim (Sum.elim u y) (Sum.elim x y') :=
        ⟨v ∘ .inl ∘ .inl, v ∘ .inl ∘ .inr, v ∘ .inr ∘ .inl, v ∘ .inr ∘ .inr, by ext ((_ | _) | _ | _) <;> rfl⟩
      obtain ⟨rfl, rfl⟩ : u' = u ∧ x' = x := by simpa [funext_iff] using e
      simp at h
      exact ⟨y', ⟨y, ⟨_, i, h.1.1⟩, _, h.2, by simp⟩, h.1.2⟩
  have f (Q : K.Sub (Unit ⊕ Unit)) : fib ((sub Q).relImage (ball 0)) = (red Q).map .snd := by
    rw [← fib_inf_ball, ← fib_lat, ← fib_map _ (lat_le_ball _), lat, ← ball_prod (ι := Unit) (κ := Unit)]
    congr 1; ext x
    simp only [Lin.Sub.mem_inf, mem_relImage, mem_map_snd, Lin.Sub.Rel, Lin.Sub.mem_prod]
    aesop
  simp only [e, f]
  exact ⟨inferInstance, inferInstance⟩

theorem len_twist_sub_mem (Y Z : K.Mod Unit) (h : k ≤ t) (w : Y ≲ Z := by within) :
    len Y (twist t Z) - len Y (twist k Z) ∈ Set.Icc ((t - k) * gens Y (twist k Z)) ((t - k) * gens Y (twist t Z)) := by
  have p := sub_nonneg.2 h
  have e : twist t Z = twist (t - k) (twist k Z) := by simp
  have a := len_eq_of_le_left (twist_le Y p) (twist t Z)
  have l := le_len_sup_twist Y (twist t Z) p
  rw [sup_comm] at a
  nth_rw 3 [e] at a
  nth_rw 1 [e] at l
  rw [len_twist _ _ _] at a
  rw [gens_twist] at l
  constructor <;> linarith [len_sup_twist_le Y (twist t Z) p]

theorem len_add_le_of_general (l : G ≤ E) (z : Z ≤ sub E) (e : lat E ≤ Z) (p : 0 ≤ k) (h : k ≤ t) (h' : t ≤ θ) :
    len (lat E) (twist k Z) + (θ - t) * exc (red G) (fib (twist t Z)) ≤
      len (lat G) (twist θ Z) + k * (exc (red E) (fib (twist k Z)) - exc (red G) (fib (twist k Z))) := by
  have i := lat_mono l
  have a := len_eq_of_le_left i (twist k Z)
  have b := len_le_mul_gens (Y := lat E) (Z := lat G ⊔ twist k Z) p (le_sup_of_le_right (by gcongr))
  rw [gens_lat, inf_of_le_left (by simp [l, z]), fib_sup (by simp), fib_lat] at b
  have c : len (lat G) (twist k Z) ≤ len (lat G) (twist t Z) := by gcongr
  have d := excess_lead_le_gens 0 (lat G) (twist t Z)
  simp only [lead_zero, fib_lat] at d
  have : exc (red E) (fib (twist k Z)) - exc (red G) (fib (twist k Z)) = rk E - rk (red G ⊔ fib (twist k Z)) := by
    simp [exc, sup_of_le_left (fib_le_red (twist_le_sub.2 z))]
  rw [this]
  linarith [(len_twist_sub_mem (lat G) Z h').1, mul_le_mul_of_nonneg_left d (sub_nonneg.2 h')]

theorem exists_general_sublattice [g.IsMean] (y : Y ≤ M) (m : M ≲ ball 0) (p : 0 ≤ k) (h : k < θ) (e : 0 < ε)
    (steady : ∀ t ≥ 0, ∃ c, Tendsto (fun z => len Y (twist t M ⊔ sub (A z))) g.ae (𝓝 c)) :
    ∃ Y' ≤ Y, g.lenShare (vanish M A fun _ => k) Y + (θ - k) * rk (span Y') ≤ g.lenShare (vanish M A fun _ => θ) Y' + ε := by
  obtain ⟨b⟩ := nonempty_basis_span Y
  generalize span Y = E at b
  obtain ⟨δ, d, d₁, d₂⟩ : ∃ δ > 0, δ ≤ θ - k ∧ δ * (θ + 1) ≤ ε :=
    ⟨min (θ - k) (ε / (θ + 1)), lt_min (by linarith) (div_pos e (by linarith)), min_le_left .., (le_div_iff₀ (by linarith)).1 (min_le_right ..)⟩
  let Z (z) := b.down (M ⊔ sub (A z))
  have Z₁ (z) : lat E ≤ Z z := b.down_self ▸ b.down_mono (le_sup_of_le_left y)
  let f (G : K.Sub Unit) (t z) := len (lat G) (twist t (Z z))
  have up {G} (l : G ≤ E) (t z) : len (b.up (lat G)) (twist t M ⊔ sub (A z)) = f G t z := by
    have : b.up (lat G) ≤ Y := (b.up_mono (lat_mono l)).trans b.up_lat.le
    rw [← b.len_down (span.mono this) (by rw [core_eq_bot (by within)]; simp)]
    simp [f, Z, inf_of_le_left (lat_le_sub_iff.2 l), ← b.down_twist]
  have bdd {G} (l : G ≤ E) (t) : Bdd (f G t) := bdd_len _ _ ⟨t, fun z => (twist t).mono ((lat_mono l).trans (Z₁ z))⟩
  let F (t z) := fib (twist t (Z z))
  have old (t) : HasLim (F t) ∧ g.IsMeanExchangeable (F t) := by simpa [F, Z, ← b.down_twist] using fib_down_eq_reduction_of_kernel_expr g A b (twist t M)
  have slope (z) : (f E (k + δ) z - f E k z) / δ ∈ Set.Icc (exc (red E) (F k z)) (exc (red E) (F (k + δ) z)) := by
    have l (t) : twist t (Z z) ≤ sub E := twist_le_sub.2 (b.down_le _)
    simpa [gens_lat, inf_of_le_left (l _), exc, F, sup_of_le_left (fib_le_red (l _)), le_div_iff₀' d, div_le_iff₀' d] using
      len_twist_sub_mem (lat E) (Z z) (le_add_of_nonneg_right (a := k) d.le) (Z₁ z).within
  obtain ⟨r, lim⟩ : ∃ r, Tendsto (fun z => (f E (k + δ) z - f E k z) / δ) g.ae (𝓝 r) := by
    obtain ⟨⟨_, c⟩, _, c'⟩ := And.intro (steady k p) (steady (k + δ) (by positivity))
    exact ⟨_, by simpa only [← up le_rfl, b.up_lat] using (c'.sub c).div_const δ⟩
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (old k) (old (k + δ))
  obtain ⟨⟨S, s, o, o₁⟩, T, t, -, o₂⟩ := And.intro (exists_common_sites (red E) (F k)) (exists_common_sites (red E) (F (k + δ)))
  obtain ⟨l, gen⟩ := exists_isGeneral (s.union t) Set.countable_empty (by simp) (On.inl o)
    (ge_of_tendsto' lim fun z => (exc_nonneg ..).trans (slope z).1) (le_of_tendsto' lim fun z => (slope z).2.trans (excess_le_rk₂ ..))
  have := gen.neBot
  obtain ⟨G, ⟨j, rank, -⟩, g₁, g₂⟩ := (gen.mem.and ((gen.generates g (F k) (fun z => On.inl (o₁ z)) d).and
    (gen.generates g (F (k + δ)) (fun z => On.inr (o₂ z)) d))).exists
  obtain ⟨G, i, rfl⟩ := exists_red_le j
  refine ⟨b.up (lat G), (b.up_mono (lat_mono i)).trans b.up_lat.le, ?_⟩
  have a₁ : (g fun z => exc (red E) (F k z) - exc (red G) (F k z)) ≤ δ := by
    refine (g.le_of_forall_pos fun ε e => (lim.eventually_le_const (lt_add_of_pos_right r e)).mono fun z h => ?_).trans g₁.le
    have := (slope z).1.trans h
    grind
  have a₂ : (g fun z => r - exc (red G) (F (k + δ) z)) ≤ δ := by
    refine (g.le_of_forall_pos fun ε e => (lim.eventually_const_le (sub_lt_self r e)).mono fun z h => ?_).trans g₂.le
    have := h.trans (slope z).2
    grind
  have b₁ := bdd le_rfl k; have b₂ := bdd i θ
  have a : (g fun z => f E k z + (θ - (k + δ)) * exc (red G) (F (k + δ) z)) ≤ g fun z => f G θ z + k * (exc (red E) (F k z) - exc (red G) (F k z)) :=
    g.mono fun z => len_add_le_of_general i (b.down_le _) (Z₁ z) p (by linarith) (by linarith)
  have r₁ : rk (span (b.up (lat G))) = r := by simp [b.iso.rk_relImage, inf_of_le_left i, core_eq_bot (y.trans_within m), ← rank]
  have r₂ : r ≤ 1 := by simpa [rank] using rk_mono (le_top (a := red G))
  have u := up le_rfl k
  simp only [b.up_lat] at u
  simp only [Weight.lenShare, vanish, up i, u, r₁]
  simp only [Weight.map_add, Weight.const_mul] at a
  simp only [Weight.map_sub, Weight.const, Weight.IsMean.mass_eq] at a₂
  nlinarith [mul_le_mul_of_nonneg_left a₁ p, mul_le_mul_of_nonneg_left a₂ (sub_nonneg.2 d₁)]

end RankTwoForms.Component
