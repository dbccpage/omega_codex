import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Independence
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.RankTwo.Foundations.Weights.Integral
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Chart
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {M C U Y Z : K.Mod Unit} {Q R : K.Sub Unit} {S : Set Site} {θ Λ : ℝ} (w : Weight P)

section
variable (f : K.Map Unit Unit)

theorem preimage_sup_right (R Q : K.Sub Unit) (h : Indep R Q := by sites) (i : Indep f.graph Q := by sites) : f.preimage (R ⊔ Q) = f.preimage R ⊔ Q := by
  simpa using Anchored.preimage_sup_pow i h

theorem act_mul_right (Y Z : K.Mod Unit) (h : Apart Y Z := by sites) (i : Apart (sub f.graph) Z := by sites) : f.act (Y * Z) = f.act Y * Z := by
  rw [mul_comm, mul_comm _ Z, mul_eq_smul, mul_eq_smul, act_eq_relImage f Y, smul_relImage, ← act_eq_relImage, left_eq_inf, act_le_iff, ← Lax.map_pow, preact_sub,
    Anchored.preimage_pow (by sites), Hom.map_sup, Lax.map_pow]
  exact le_sup_of_le_right (smul_le_span_pow ..)

theorem len_act_left (v : f.act Y ≲ Z) : len (f.act Y) Z = len Y (f.submodulePreimage Z) := by
  have : Y ≲ f.submodulePreimage Z := v.imp fun _ h => act_le_iff.1 (by simpa)
  rw [← len_inf, ← act_inf_preact, len_act_act f Y (Y ⊓ f.submodulePreimage Z)]
  have : sub f.ker ≤ f.submodulePreimage Z := by rw [← preact_sub]; gcongr; simp
  exact len_congr_right (by order)

theorem lenHull_act {B : P → K.Mod Unit} (u : f.act Y ≲ᵤ B) (l : 0 ≤ Λ) : w.lenHull Λ (f.act Y) B = w.lenHull Λ Y fun z => f.submodulePreimage (B z) := by
  have v : Y ≲ᵤ fun z => f.submodulePreimage (B z) := u.imp fun _ h z => act_le_iff.1 (by simpa using h z)
  have e {J} (j : J ≤ Y) : w.lenShare B (f.act J) = w.lenShare (fun z => f.submodulePreimage (B z)) J :=
    w.congr fun z => len_act_left f ((act_mono f j).trans_within (u.within z))
  refine le_antisymm (w.le_lenHull fun J j k => ?_) (w.le_lenHull fun J j k => ?_)
  · grw [w.lenHull_le Λ B (act_mono f j) (k.act f), e j, len_act_le f Y J]
  · have : Y ≲ f.submodulePreimage J := k.imp fun _ h => act_le_iff.1 (by simpa)
    grw [w.lenHull_le_inf Λ Y _ (f.submodulePreimage J), ← e inf_le_left, act_inf_preact, inf_of_le_right j, len_act_left f k]

end

theorem integral_le_len {f : ℝ → ℝ} (i : Y ≤ ball 0) (p : 0 ≤ θ) (m : IntervalIntegrable f MeasureTheory.volume 0 θ)
    (h : ∀ u ∈ Set.Icc 0 θ, f u ≤ exc (lead u Y) (lead u Z)) : ∫ u in 0..θ, f u ≤ len Y (ball θ ⊔ Z) := by
  have : len Y (ball θ ⊔ Z) = len (Y ⊔ Z ⊓ ball 0) (Z ⊓ ball 0 ⊔ ball θ) := by
    rw [len_sup_of_le le_sup_left, sup_comm _ (ball θ), ← sup_inf_assoc_of_le _ (ball_le_ball p), len_inf_of_le i]
  rw [this, len_sup_ball_eq_integral le_sup_right (sup_le i inf_le_right) p]
  refine intervalIntegral.integral_mono_on p m ((intervalIntegrable_rk_lead ..).sub (intervalIntegrable_rk_lead ..)) fun u k => (h u k).trans ?_
  rw [← excess_of_ge₂ (lead_mono le_rfl le_sup_right), lead_inf_ball _ k.1]; exact excess_mono₃ (lead_mono le_rfl le_sup_left) le_rfl

theorem hull_lead_le (i : Y ≤ ball 0) (B : P → K.Mod Unit) (p : 0 ≤ θ) (l : 0 ≤ Λ) :
    θ * w.hull Λ (fib Y) (fun z => lead θ (B z)) ≤ w.lenHull Λ Y fun z => ball θ ⊔ B z := w.le_lenHull fun J j v => by
  have m : Antitone fun u => exc (fib Y) (lead u J) := fun _ _ h => excess_mono₃ le_rfl (lead_mono h le_rfl)
  have n (z) : Monotone fun u => exc (lead u J) (lead θ (B z)) := fun _ _ h => excess_mono₃ (lead_mono h le_rfl) le_rfl
  have k : Monotone fun u => Λ * w fun z => exc (lead u J) (lead θ (B z)) := fun _ _ h => mul_le_mul_of_nonneg_left (w.mono (n · h)) l
  have a := integral_le_len (Z := J) i p m.intervalIntegrable fun u k => excess_mono₃ (by simpa using lead_mono k.1 (le_refl Y)) le_rfl
  have b (z) := integral_le_len (Z := B z) (j.trans i) p (n z).intervalIntegrable fun u k => excess_mono₃ le_rfl (lead_mono k.2 le_rfl)
  have d := bdd_len J fun z => ball θ ⊔ B z
  grw [← len_mono_right Y (le_sup_right (a := ball θ)), ← a, Weight.lenShare,
    ← w.mono b (.of_le (fun z => intervalIntegral.integral_nonneg p fun _ _ => exc_nonneg ..) b d) d]
  rw [w.integral_of_monotone n _ _ (by fun_prop), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add m.intervalIntegrable k.intervalIntegrable]
  simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) p intervalIntegrable_const (m.intervalIntegrable.add k.intervalIntegrable) fun u _ =>
    w.hull_le Λ (fib Y) (fun z => lead θ (B z)) (lead u J)

variable (c : Chart M) (d : Chart C) (A B : P → K.Sub Unit)

def down (Y : K.Mod Unit) : K.Mod Unit := sub c.E ⊓ c.φ.submodulePreimage Y
def ker (z : P) : K.Sub Unit := c.E ⊓ c.φ.preimage (A z)
def plain : Samp K P := sampledSystem₂ c.E (c.ker A)

instance [HasLim A] : HasLim (c.ker A) := by unfold ker; infer_instance
instance [HasLim A] : HasLim (c.kernel A) := HasLim.point (X := c.ker A) fun _ => red

theorem kernel_eq : c.kernel A = fun z => red (c.ker A z) := rfl
theorem ker_le (z) : c.ker A z ≤ c.E := inf_le_left
theorem kernel_le (z) : c.kernel A z ≤ red c.E := red.mono inf_le_left
theorem image_eq : c.φ.image c.E = span M := by simpa using congr(span $c.act)
theorem act_coords (i : Y ≤ M) : c.φ.act (lat c.E ⊓ c.φ.submodulePreimage Y) = Y := by rw [act_inf_preact, c.act, inf_of_le_right i]
theorem down_sub (z) : c.down (sub (A z)) = sub (c.ker A z) := by simp [down, ker]
theorem leads_le (Y) : c.leads Y ≤ red c.E := fib_le_red (inf_le_of_left_le (lat_le_sub _))
@[gcongr] theorem leads_mono (i : Y ≤ Z) : c.leads Y ≤ c.leads Z := by unfold leads; gcongr
@[simp] theorem leads_self : c.leads M = red c.E := by rw [leads, inf_of_le_left (act_le_iff.1 c.act.le), fib_lat]

theorem down_sup (i : U ≤ sub c.E) (Z) : c.down (c.φ.act U ⊔ Z) = U ⊔ c.down Z := by
  rw [down, down, inf_comm _ (c.φ.submodulePreimage Z), ← sup_inf_assoc_of_le _ i, inf_comm]; congr 1
  refine le_antisymm (fun x m => ?_) (sup_le (act_le_iff.1 le_sup_left) (preact_mono _ le_sup_right))
  obtain ⟨_, a, z, b, e⟩ := mem_sup.1 ((mem_preact _).1 m)
  obtain ⟨u, k, rfl⟩ := (mem_act _).1 a
  exact mem_sup.2 ⟨u, k, x - u, by simpa [mem_preact, ← e], by simp⟩

theorem leads_sup (i : Y ≤ M) (Z) : c.leads (Y ⊔ Z) = c.leads Y ⊔ c.leads Z := by
  have e (Y) : c.leads Y = fib (c.down Y) := by rw [leads, lat, inf_right_comm, fib_inf_ball, down]
  rw [e, e Z, leads, ← fib_sup (inf_le_of_left_le (lat_le_ball _)), ← c.down_sup (inf_le_of_left_le (lat_le_sub _)), c.act_coords i]

theorem excess_ker₂ (z) : exc c.E (c.ker A z) = exc (span M) (A z) := by
  have a := c.φ.rk_exact c.E
  have b := c.φ.rk_exact (c.ker A z)
  rw [ker, c.φ.image_inf_preimage, inf_assoc, inf_of_le_right (c.φ.preimage_mono bot_le)] at b
  rw [excess_of_ge₂ (c.ker_le A z), GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← c.image_eq, ker]; linarith

theorem excess_kernel (z) : exc (red c.E) (c.kernel A z) = exc (span M) (A z) := by
  rw [← c.excess_ker₂, excess_of_ge₂ (c.kernel_le A z), excess_of_ge₂ (c.ker_le A z)]; simp [kernel_eq]

theorem fibre_self [HasLim A] : c.fibre A M = (c.plain A).map red := by rw [plain, Samp.map_sampled_of_le _ (c.ker_le A), fibre, leads_self, kernel_eq]

theorem rank_fibre [HasLim A] (z) : (c.fibre A M).rank z = exc (span M) (A z) := by simp [fibre, excess_kernel]

variable {w A} in
theorem steady (h : w.SteadyUnderRelations A) : w.SteadyUnderRelations (c.ker A) := by
  have := (h.relImage c.φ.graph.relSymm).inf c.E
  simp only [relImage_relSymm] at this; exact this

variable {w A} in
theorem sample_steadyUnderRelations_ker_of_steady [HasLim A] (i : M ≤ lat Q) (h : (sampledSystem₂ Q A).Steady w) : w.SteadyUnderRelations (c.ker A) := by
  obtain ⟨g, -, e⟩ := Samp.exists_perm Q A
  have : c.E ≤ c.φ.preimage Q := Lin.Map.image_le_iff.1 (by simpa [c.image_eq] using span.mono i)
  convert c.steady (Weight.SteadyUnderRelations.perm h g⁻¹) using 1
  ext1 z; simp [ker, e, c.φ.preimage_inf, ← inf_assoc, this]

theorem exists_iso (M : K.Mod Unit) (v : M ≲ ball 0 := by within) :
    ∃ c : Chart M, Function.Bijective c.φ ∧ c.E = span M ∧ ∀ {P : Type} (A : P → K.Sub Unit) [HasLim A], (sampledSystem₂ (span M) A).Iso (c.plain A) := by
  obtain ⟨f, i, e⟩ := exists_act_lat (A := span M) (core_eq_bot v) rfl
  refine ⟨⟨f, _, e⟩, i, rfl, fun A _ => ?_⟩
  have k : GraphIso ((span M).comap .fst ⊓ f.graph) ⊥ (span M) ⊥ (f.image (span M)) := by
    constructor <;> ext <;> simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr] <;> simp +contextual [map_eq_zero_iff f i.1, eq_comm (a := (0 : Unit → K.M))]
  rw [image_eq ⟨f, _, e⟩] at k
  convert Samp.iso_sampled_relImage k.symm A using 1
  refine congrArg (sampledSystem₂ (span M)) (funext fun z => ?_); ext; simp [ker, and_comm]

theorem nonempty (M : K.Mod Unit) (v : M ≲ ball 0 := by within) : Nonempty (Chart M) := (exists_iso M).nonempty

theorem inf_preact (i : U ≤ sub c.E) (θ Z) : U ⊓ c.φ.submodulePreimage (twist θ M ⊔ Z) = U ⊓ (ball θ ⊔ c.down Z) := by
  have := c.down_sup (U := twist θ (lat c.E)) (by simp) Z
  rw [act_twist, c.act, twist_lat, inf_sup_assoc_of_le _ inf_le_left] at this
  rw [← inf_of_le_left i, inf_assoc, inf_assoc]; exact congrArg _ this

theorem lenHull_eq (i : U ≤ lat c.E) (θ : ℝ) (B : P → K.Mod Unit) (l : 0 ≤ Λ) :
    w.lenHull Λ (c.φ.act U) (fun z => twist θ M ⊔ B z) = w.lenHull Λ U fun z => ball θ ⊔ c.down (B z) := by
  have := (act_mono c.φ i).trans c.act.le
  rw [lenHull_act w _ (by within_all) l]; exact w.lenHull_congr fun z => c.inf_preact (i.trans (lat_le_sub _)) ..

theorem hull_le (i : Y ≤ M) (θ Λ : ℝ) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    θ * w.hull Λ (c.leads Y) (c.kernel A) ≤ w.lenHull Λ Y (vanish M A fun _ => θ) := by
  have := hull_lead_le w (Y := lat c.E ⊓ c.φ.submodulePreimage Y) (inf_le_of_left_le (lat_le_ball _)) (fun z => c.down (sub (A z))) p l
  rw [← c.lenHull_eq w inf_le_left θ _ l, c.act_coords i] at this
  simp only [down_sub, lead_sub] at this; exact this

variable {w A} in
theorem tendsto_hull (h : w.SteadyUnderRelations (c.ker A)) (i : Y ≤ M) (Λ : ℝ) (l : 0 ≤ Λ := by positivity) :
    Tendsto (fun θ => w.lenHull Λ Y (vanish M A fun _ => θ) / θ) (𝓝[>] 0) (𝓝 (w.hull Λ (c.leads Y) (c.kernel A))) := by
  refine tendsto_order.2 ⟨fun a k => eventually_nhdsWithin_of_forall fun θ (p : 0 < θ) => k.trans_le ((le_div_iff₀' p).2 (c.hull_le w A i θ Λ)), fun a k => ?_⟩
  obtain ⟨_, j, k⟩ := w.exists_lt_of_hull_lt k
  obtain ⟨J, j, rfl⟩ := exists_lift j
  have b : lat c.E ⊓ c.φ.submodulePreimage Y ≤ ball 0 := inf_le_of_left_le (lat_le_ball _)
  have t := (tendsto_len_sup_div b (lat J)).add ((w.steady_iff.1 h.steady J).const_mul Λ)
  rw [fib_lat] at t
  filter_upwards [t.eventually_lt_const k, self_mem_nhdsWithin] with θ k (p : 0 < θ)
  have := c.lenHull_eq w (inf_le_left (b := c.φ.submodulePreimage Y)) θ (fun z => sub (A z)) l
  rw [c.act_coords i] at this
  refine lt_of_le_of_lt ?_ k
  grw [vanish_def, this, w.lenHull_le_add_len Λ (lat c.E ⊓ c.φ.submodulePreimage Y) (lat J ⊔ ball θ) fun z => ball θ ⊔ c.down (sub (A z)),
    w.lenHull_le_mul Λ (lat J ⊔ ball θ) fun z => ball θ ⊔ c.down (sub (A z)), w.lenShare_sup_of_le fun _ => le_sup_left]
  simp only [down_sub, excMod, Weight.lenShare, w.div_const, sup_comm (ball θ)]; exact le_of_eq (by ring)

structure Sits (S : Set Site) : Prop where
  φ : On S c.φ.graph
  E : On S c.E

theorem Sits.lies {c : Chart M} (o : c.Sits S) : Lies S M := c.act ▸ Lies.act (lies_lat.2 o.E) o.φ

theorem Sits.mono {c : Chart M} {T} (o : c.Sits S) (l : S ⊆ T) : c.Sits T := ⟨On.mono o.φ l, On.mono o.E l⟩

theorem Sits.ker {c : Chart M} {A : P → K.Sub Unit} {z} (o : c.Sits S) (a : On S (A z)) : On S (c.ker A z) := by unfold Chart.ker; sites [o.φ, o.E]

theorem exists_sits : ∃ S : Set Site, S.Countable ∧ c.Sits S := by
  obtain ⟨S, s, a⟩ := exists_on c.φ.graph
  obtain ⟨T, t, b⟩ := exists_on c.E
  exact ⟨_, s.union t, On.inl a, On.inr b⟩

@[simps] def copy (g : Equiv.Perm Site) : Chart (move g M) := ⟨(perm g).onMap c.φ, perm g c.E, by rw [← move_lat, ← move_act, c.act]⟩

theorem Sits.copy {c : Chart M} (o : c.Sits S) (g : Equiv.Perm Site) : (c.copy g).Sits (g '' S) := ⟨by simpa using On.image o.φ g, On.image o.E g⟩

theorem plain_copy [HasLim A] (g) : (c.copy g).plain (fun z => perm g (A z)) = c.plain A := by
  rw [plain, plain, ← sampled_perm g c.E]; congr 1; ext1 z; simp [ker]

variable {c d} (o : c.Sits S) (o' : d.Sits Sᶜ)
include o o'

theorem act_mul_mul (y : Lies S Y := by sites) (z : Lies Sᶜ Z := by sites) : (c.φ * d.φ).act (Y * Z) = c.φ.act Y * d.φ.act Z := by
  have := o.φ; have := o'.φ; have := Lies.act z o'.φ
  rw [act_mul, mul_comm Y, act_mul_right d.φ Z Y, mul_comm, act_mul_right c.φ Y (d.φ.act Z)]

@[simps] def mul : Chart (M * C) := ⟨c.φ * d.φ, c.E ⊓ d.E, by have := o.E; have := o'.E; rw [← lat_mul_lat, act_mul_mul o o', c.act, d.act]⟩

variable {A B} (a : ∀ z, On S (A z)) (b : ∀ z, On Sᶜ (B z))
include a b

theorem ker_mul (z) : (mul o o').ker (fun z => A z ⊔ B z) z = c.E ⊓ d.E ⊓ (c.ker A z ⊔ d.ker B z) := by
  have := o.φ; have := o'.φ
  rw [ker, ker, ker, inf_inf_sup o.E (by sites) o'.E (by sites)]
  change _ ⊓ (c.φ.comp d.φ).preimage _ = _
  rw [Lin.Map.preimage_comp, preimage_sup_right c.φ (A z) (B z), sup_comm, preimage_sup_right d.φ (B z) (c.φ.preimage (A z)), sup_comm, mul_E]

theorem plain_mul [HasLim A] [HasLim B] : (mul o o').plain (fun z => A z ⊔ B z) = c.plain A * d.plain B := by
  rw [plain, plain, plain, sampledSystem_mul o.E (o.ker <| a ·) o'.E (o'.ker <| b ·), funext (ker_mul o o' a b), mul_E, sampled_inf_kernel]

theorem fibre_mul [HasLim A] [HasLim B] : (mul o o').fibre (fun z => A z ⊔ B z) (M * C) = c.fibre A M * d.fibre B C := by
  simp [fibre_self, plain_mul o o' a b]

end RankTwoForms.Congruence.Fibre.Chart
