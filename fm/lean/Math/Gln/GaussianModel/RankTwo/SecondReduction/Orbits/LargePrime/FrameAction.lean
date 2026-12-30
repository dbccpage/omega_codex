import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.IntegralNumbers
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Moduli
import Gln.GaussianModel.RankTwo.Points.Grid.Action.IntegralMatrices

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology ValuedField
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Reduction (Reduces Keeps)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {ι κ κ' α : Type} [Finite ι] [Finite κ] [Finite κ'] [Finite α]

section
variable {L L' : Lin} [Ranked L] [Ranked L'] {φ : Spec L L'} (𝒜 : Acts Q R L)

theorem reduces_iff_graph {f : L.Map ι κ} {g : L'.Map ι κ} : Reduces φ f g ↔ φ f.graph = g.graph :=
  ⟨fun r => Lin.Sub.rel_ext fun x y => (r.rel_iff (fun _ _ => Lin.Map.rel_graph) x y).trans Lin.Map.rel_graph.symm,
    fun e => ⟨_, fun _ _ => Lin.Map.rel_graph, fun _ _ => e ▸ Lin.Map.rel_graph⟩⟩

theorem exists_acts_spec (h : ∀ a, Entries R a → (φ (𝒜.act a).graph).map .fst = ⊤) :
    ∃ ℬ : Acts Q R L', ∀ {a}, Entries R a → φ (𝒜.act a).graph = (ℬ.act a).graph := by
  have k (f : L.Map Unit Unit) : ∃ g : L'.Map Unit Unit, ∀ {g' : L'.Map Unit Unit}, Reduces φ f g' → g = g' := by
    by_cases e : ∃ g : L'.Map Unit Unit, Reduces φ f g
    · exact e.imp fun _ r _ s => DFunLike.coe_injective (r.unique s)
    · exact ⟨0, fun r => (e ⟨_, r⟩).elim⟩
  choose v k using k
  have r {a} (e : Entries R a) : Reduces φ (𝒜.act a) (v (𝒜.act a)) := by
    have z : (φ (𝒜.act a).graph).comap .inr = ⊥ := by simpa [h a e] using rk_map_fst_add (φ (𝒜.act a).graph)
    have r := reduces_iff_graph.2 (Lin.Map.graph_ofGraph _ (h a e) z).symm
    rwa [k _ r]
  exact ⟨⟨fun a => v (𝒜.act a), k _ (𝒜.act_one ▸ .id), fun h e => by rw [𝒜.act_congr h e], fun h h' => k _ (𝒜.act_add h h' ▸ (r h).add (r h')),
    fun h h' => k _ (𝒜.act_mul h h' ▸ (r h).comp (r h'))⟩, fun e => reduces_iff_graph.1 (r e)⟩

variable {𝒜} in
theorem spec_op [RingClosed R] {ℬ : Acts Q R L'} (e : ∀ {a}, Entries R a → φ (𝒜.act a).graph = (ℬ.act a).graph) {μ ν : τ → Type} [∀ i, Fintype (μ i)]
    [∀ i, Fintype (ν i)] (A : Space Q μ κ) (B : Space Q ν κ') {a} (h : Entries R a) : φ (𝒜.op A B a).graph = (ℬ.op A B a).graph := by
  have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  rw [← reduces_iff_graph, funext₂ (𝒜.op_apply A B), funext₂ (ℬ.op_apply A B)]
  exact .blocks (u := fun l k x => 𝒜.act (A.part B a l k) (fun _ => x) ()) (u' := fun l k x => ℬ.act (A.part B a l k) (fun _ => x) ())
    fun l k => reduces_iff_graph.2 (e (h.part A B l k))

end

section
variable {K : Lin} [Tensor K] [ValuedField K] {f : K.Map ι κ} {g : K.Res.Map ι κ} (h : ValuedField.red f.graph = g.graph)
include h

theorem image_ball_eq : (sub.onMap f).image (ball 0) = (lat f.graph).map .snd := by
  have e : ball 0 = (lat f.graph).map .fst := by simpa using lat_map (A := f.graph) (f := .fst) (by simp [h])
  have k {x y} : (sub f.graph).Rel x y ↔ sub.onMap f x = y := by rw [Hom.map_graph, Lin.Map.rel_graph]
  ext y
  rw [Lin.Map.mem_image, Lin.Sub.mem_map_snd]
  refine exists_congr fun x => ⟨fun ⟨m, r⟩ => ?_, fun m => ⟨e ▸ Lin.Sub.mem_map_fst.2 ⟨y, m⟩, k.1 m.1⟩⟩
  obtain ⟨z, m⟩ := Lin.Sub.mem_map_fst.1 (e ▸ m)
  rwa [← r, k.1 m.1]

theorem image_ball_le : (sub.onMap f).image (ball 0) ≤ ball 0 := image_ball_eq h ▸ map_le_ball _ inf_le_right

theorem fib_image_ball : fib ((sub.onMap f).image (ball 0)) = g.range := by
  rw [image_ball_eq h, fib_map _ (Y := lat f.graph) inf_le_right, fib_lat, h, ← Lin.Sub.relImage_top]; rfl

end

section
variable {I : Type} [Countable I] {𝒰 : Ultrafilter I} {L : Lin} [Tensor L]

theorem ultralimitMap_tuple (f : I → α → L.Map ι κ) : ultralimitMap 𝒰 (fun i => Lin.Map.tuple (f i)) = .tuple fun a => ultralimitMap 𝒰 (f · a) :=
  Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp [Lin.Map.graph_tuple])

theorem ultralimitMap_pair (f g : I → L.Map ι κ) : ultralimitMap 𝒰 (fun i => (f i).pair (g i)) = (ultralimitMap 𝒰 f).pair (ultralimitMap 𝒰 g) := by
  simp only [Lin.Map.pair, ultralimitMap_comp, ultralimitMap_ofMat]
  congr 1
  exact Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp [Lin.Map.graph_prod, Lin.Sub.relProd])

theorem ultralimitMap_congr {f g : I → L.Map ι κ} (h : ∀ᶠ i in 𝒰, f i = g i) : ultralimitMap 𝒰 f = ultralimitMap 𝒰 g :=
  Lin.Map.graph_injective (by rw [← ultralimit_graph, ← ultralimit_graph]; exact ultralimit_congr₄ (h.mono fun _ => congrArg _))

variable {q : I → ℕ+} {Q : I → Width τ} (hQ : (along τ 𝒰 q).Poly fun i => Q i.1 i.2) {R : I → (τ → Qbar) → Prop} (l : ∀ i x, R i x → Adm x)
  (Φ : ∀ i, Acts (Q i) Adm L)

def actsAlong : Acts (widthAlong 𝒰 q Q hQ) (Along 𝒰 q R) (FieldUltrapower 𝒰 L) where
  act a := ultralimitMap 𝒰 fun i => (Φ i).act fun n => a (i, n)
  act_one := (ultralimitMap_congr (.of_forall fun i => (Φ i).act_one.trans Lin.Map.ofMat_one.symm)).trans ((ultralimitMap_ofMat ..).trans Lin.Map.ofMat_one)
  act_congr h e := ultralimitMap_congr <| ((entries_along.1 h).and (eventually_along.1 e)).mono fun i h => (Φ i).act_congr (h.1.mono (l i)) h.2
  act_add h k := by
    have e {L : Lin} (f g : L.Map Unit Unit) : f + g = (Lin.Map.ofMat (.fst + .snd)).comp (f.pair g) := by ext; simp
    refine (ultralimitMap_congr <| ((entries_along.1 h).and (entries_along.1 k)).mono fun i h => (Φ i).act_add (h.1.mono (l i)) (h.2.mono (l i))).trans ?_
    simp only [e, ultralimitMap_comp, ultralimitMap_ofMat, ultralimitMap_pair]
  act_mul h k := (ultralimitMap_congr <| ((entries_along.1 h).and (entries_along.1 k)).mono fun i h => (Φ i).act_mul (h.1.mono (l i)) (h.2.mono (l i))).trans (ultralimitMap_comp ..)

theorem actsAlong_oper (T) : (actsAlong hQ l Φ).oper κ κ' T = ultralimitMap 𝒰 fun i => (Φ i).oper κ κ' fun n => T (i, n) := by
  simp only [Acts.oper, Acts.op, Acts.blocks, Lin.Map.matrix, Lin.Map.cotuple, Lin.Map.pi, ultralimitMap_comp, ultralimitMap_ofMat, ultralimitMap_tuple]; rfl

end
end RankTwoForms.Integers.Orbits

namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology RankTwoForms.Integers.Orbits ValuedField Grid.Action
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) [Countable F.I] {κ κ' : Type} [Finite κ] [Finite κ']
  {Q : F.I → Width τ} {hQ : F.scale.Poly fun i => Q i.1 i.2} (Φ : ∀ i, Frame W (Q i))

structure IsLimit (𝒜 : Ordinary (widthAlong F.𝒰 F.q Q hQ) F.Integral F.K) : Prop where
  sites (i) : (Φ i).sites = 𝒜.sites
  act {a} : Entries F.Integral a → (𝒜.act a).graph = F.limit.lim fun i => ((Φ i).act fun n => a (i, n)).graph

variable (hQ) in
theorem exists_isLimit {S} (s : ∀ i, (Φ i).sites = S) : ∃ 𝒜, F.IsLimit (hQ := hQ) Φ 𝒜 ∧ 𝒜.sites = S := by
  let U := actsAlong hQ (R := fun i => W.Integral (W.primes.div (F.p i))) (fun _ _ h => h.adm) fun i => (Φ i).toActs
  have e (a) : F.limit.point (U.act a).graph = F.limit.lim fun i => ((Φ i).act fun n => a (i, n)).graph := congrArg _ (ultralimit_graph ..).symm
  have t (a) (h : Entries F.Integral a) : (ValuedField.red (F.limit.point (U.act a).graph)).map .fst = ⊤ := by
    refine eq_of_le_of_rk_le le_top (e a ▸ F.limit.le_rk_map_red_iff.2 fun θ p ε z => ((ord_pos F).and (entries_along.1 h)).mono fun i ⟨o, h⟩ => ?_)
    rw [testAt_eq_redAt Rows.power_one_nonneg o p, ← (Φ i).graph_modAt Rows.power_one_nonneg o (mul_pos o p)
      (h.mono fun _ h => h.of_le_smul Rows.power_one_nonneg (power_eq ..).le)]
    simpa using z.le
  obtain ⟨𝒜, a⟩ := exists_acts_spec (φ := F.limit.point.toSpec) U fun a h => red_eq_top.1 (top_unique (t a h ▸ Lax.map_le ..))
  obtain ⟨ℬ, b⟩ := exists_acts_spec (φ := (ValuedField.red (K := F.K)).toSpec) 𝒜 fun c h => a h ▸ t c h
  obtain ⟨i⟩ := nonempty_of_neBot (F.𝒰 : Filter F.I)
  refine ⟨⟨𝒜, ℬ, S, s i ▸ (Φ i).finite.countable, fun h => ?_, b⟩, ⟨s, fun h => (a h).symm.trans (e _)⟩, rfl⟩
  rw [Class.HasMap, ← a h, e]
  exact F.limit.on_lim ((entries_along.1 h).mono fun i h => s i ▸ (Φ i).on_act h.adm)

theorem integral_q_pow {n : F.scale → ℕ} (s : Short n) : F.Integral fun i => ((F.q i.1 : ℕ) : Qbar) ^ n i := F.integral_pow (F.nat_mem (F.q ·)) s

theorem integral_gen_pow {n : F.scale → ℕ} (s : Short n) : F.Integral fun i => intEmb (F.p i.1).gen ^ n i := F.integral_pow F.gen_mem s

namespace IsLimit
variable {F Φ} {𝒜 : Ordinary (widthAlong F.𝒰 F.q Q hQ) F.Integral F.K} (h : F.IsLimit Φ 𝒜) {θ : ℝ}
include h

theorem oper [(widthAlong F.𝒰 F.q Q hQ).Linear] {T} (t : IsOper F.Integral T) :
    (𝒜.oper κ κ' T).graph = F.limit.lim fun i => ((Φ i).oper κ κ' fun n => T (i, n)).graph := by
  rw [ValuedLimit.lim, ultralimit_graph, ← actsAlong_oper hQ (R := fun i => W.Integral (W.primes.div (F.p i))) (fun _ _ h => h.adm) fun i => (Φ i).toActs]
  exact (spec_op (φ := F.limit.point.toSpec) (fun e => by rw [h.act e, ValuedLimit.lim, ultralimit_graph]; rfl) _ _ t.block).symm

theorem image_ball (z : 0 ≤ θ) : (sub.onMap (𝒜.act fun i => ((F.q i.1 : ℕ) : Qbar) ^ F.low.len θ i • 1)).image (ball 0) = ball θ := by
  obtain ⟨f, e⟩ := (Laurent.Op.exists_graph (Γ := (𝒜.act fun i => ((F.q i.1 : ℕ) : Qbar) ^ F.low.len θ i • 1).graph)).2 (by simp)
  rw [← image_scalar F Φ h.sites z (f := f) ⟨e.trans (h.act (.scalar (F.integral_q_pow (F.low.short_len θ))))⟩, Component.opImage, e, Hom.map_graph]; rfl

theorem kills (p : 0 < θ) : 𝒜.res.Kills fun i => ((F.q i.1 : ℕ) : Qbar) ^ F.low.len θ i := by
  have i := F.integral_q_pow (F.low.short_len θ)
  have e := fib_image_ball (𝒜.red_act (.scalar i))
  rw [h.image_ball p.le, fib_ball p] at e
  exact ⟨i, Lin.Map.ext fun x => Lin.Sub.mem_bot.1 (e ▸ Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)⟩

theorem invertible (z : 0 ≤ θ) : (fun i : F.scale => ((F.q i.1 : ℕ) : Qbar) ^ F.low.len θ i) ∈ invertibles 𝒜.toActs := by
  refine ⟨F.integral_q_pow (F.low.short_len θ), (Lin.Map.surjective_iff _).2 ?_⟩
  have e := congrArg (span ·) (h.image_ball z)
  rwa [Lin.Map.image, ← Hom.map_graph, Hom.map_relImage, span_sub, span_ball, span_ball] at e

theorem invertible_res {k} (r : F.low.Ratio k 0) : (fun i : F.scale => ((F.q i.1 : ℕ) : Qbar) ^ k i) ∈ invertibles 𝒜.res := by
  have i := F.integral_q_pow (F.low.short_of_ratio r)
  have l := image_ball_le (𝒜.red_act (.scalar i))
  refine ⟨i, (Lin.Map.surjective_iff _).2 ?_⟩
  rw [← fib_image_ball (𝒜.red_act (.scalar i)), fib_eq_top]
  refine (eq_ball_of_between l le_rfl (fun θ p => ?_) fun _ a b => (a.not_gt b).elim).ge
  have j := F.integral_q_pow (n := fun i => F.low.len θ i - k i) ((F.low.short_len θ).mono (.of_forall fun _ => Nat.sub_le ..))
  have e := (𝒜.act_congr (.scalar (F.integral_q_pow (F.low.short_len θ))) ((F.low.le_len r p).mono fun i l => by
    rw [smul_mul_smul_comm, mul_one, pow_mul_pow_sub _ l])).trans (𝒜.act_mul (.scalar i) (.scalar j))
  rw [← h.image_ball p.le, e, Hom.onMap_mul, Lin.Map.mul_eq_comp, Lin.Map.image_comp]
  exact Lin.Map.image_mono _ (image_ball_le (𝒜.red_act (.scalar j)))

end IsLimit
end RankTwoForms.Points.Far
