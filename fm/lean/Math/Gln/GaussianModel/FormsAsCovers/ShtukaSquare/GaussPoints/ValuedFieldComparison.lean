import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Main
import Gln.GaussianModel.QuaternionForms.Specialisation.Scale.Splitting
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Operators

noncomputable section
namespace FormsAsCovers.Blur.Gauss.Bridge
open GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology Function RankTwoForms RankTwoForms.ValuedField GaussianFoundations.Lin.Sub MeasureTheory
open GaussianFoundations hiding red
open QuaternionForms (CField VField OpsIn consts)
open QuaternionForms.SpecialPoints (act null)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {s t : ℝ} {a b : Op K}

def onMod : Op K →+* Op (Data.lin K) := Op.mapHom sub

theorem graph_onMod (a : Op K) : (onMod a).graph = sub a.graph := by simp [onMod]

def Sends (t : ℝ) (a : Op K) : Prop := ∀ ⦃r x⦄, (fun _ : Unit => x) ∈ (ball r : K.Mod _) → (fun _ : Unit => onMod a x) ∈ (ball (r + t) : K.Mod _)

theorem image_le_iff {r} : (sub a.graph).relImage (ball r) ≤ ball t ↔ ∀ x, (fun _ : Unit => x) ∈ (ball r : K.Mod _) → (fun _ : Unit => onMod a x) ∈ (ball t : K.Mod _) := by
  simp only [SetLike.le_def, mem_relImage, ← graph_onMod, Op.rel_graph]
  exact ⟨fun h x m => h ⟨_, m, rfl⟩, fun h y ⟨x, m, e⟩ => by simpa only [e] using h (x ()) m⟩

theorem sends_iff : Sends t a ↔ (sub a.graph).relImage (ball 0) ≤ ball t :=
  ⟨fun h => image_le_iff.2 fun _ m => zero_add t ▸ h m, fun h r => image_le_iff.1 (by simpa using (twist r).mono h)⟩

theorem Sends.mono (h : Sends t a) (l : s ≤ t) : Sends s a := sends_iff.2 ((sends_iff.1 h).trans (by gcongr))
theorem Sends.mul (h : Sends s a) (k : Sends t b) : Sends (t + s) (a * b) := fun _ _ m => by rw [← add_assoc, map_mul]; exact h (k m)

theorem Sends.of_lt (h : ∀ s < t, Sends s a) : Sends t a := by
  simp only [sends_iff] at *
  refine le_of_len ⟨1, by grw [h (t - 1) (by simp)]; simp⟩ (le_of_forall_pos_le_add fun ε z => ?_)
  exact (ValuedField.len_mono (Y := ball (t - ε)) (Z := ball t) (h _ (by simpa)) le_rfl).trans (by rw [len_ball_ball (by linarith)]; simp)

theorem Sends.of_value {b} (h : QuaternionForms.HasValue (red (K := K)).toSpec a b) : Sends 0 a := sends_iff.2 <| image_le_iff.2 fun x m => by
  have top := (Op.exists_graph.1 ⟨a, rfl⟩).1
  rw [← lat_top, ← top, lat_map (by rw [top, QuaternionForms.HasValue.exists_iff_top.1 ⟨_, h⟩]; simp), mem_map_fst] at m
  obtain ⟨y, r, k⟩ := m
  rw [show onMod a x = y () from Op.rel_graph (v := fun _ => x) |>.1 (graph_onMod a ▸ r)]
  simpa using mem_comap.1 (ball_le_comap .snd 0 k)

theorem Sends.value (h : Sends t a) (z : 0 < t) : QuaternionForms.HasValue (red (K := K)).toSpec a 0 := by
  refine eq_of_le_of_rk_le ?_ (by simp)
  have zero {K : Lin} : (0 : Op K).graph = ker .snd := by
    ext x; rw [← Sum.elim_comp_inl_inr x]; exact Op.rel_graph.trans (by simp [funext_iff, eq_comm, Unique.forall_iff])
  rw [zero, Lin.Sub.ker, ← map_le_iff, ← lead_lat _ le_rfl, ← lead_map _ inf_le_right, lead_eq_bot (le_trans (fun y m => ?_) (sends_iff.1 h)) z]
  obtain ⟨x, r, k⟩ := mem_map_snd.1 m
  exact mem_relImage.2 ⟨x, by simpa using mem_comap.1 (ball_le_comap .fst 0 k), r⟩

variable (K) in
theorem exists_power (t : ℝ) : ∃ a : Op K, IsUnit a ∧ (∀ g : Equiv.Perm Site, g • a = a) ∧ ∀ x, onMod a x = scalar t x := by
  have e {ι : Type} [Finite ι] {X Y : K.Sub ι} (h : sub X = sub Y) : X = Y := by simpa only [span_sub] using congrArg (span ·) h
  obtain ⟨a, h⟩ := (Op.exists_graph (Γ := scalarGraph (K := K) t)).2 ⟨e (by ext x; rw [Hom.map_map, mem_map_fst]; simpa [Lin.Sub.Rel, mem_scalarGraph] using ⟨fun _ => _, rfl⟩),
    e (by ext; simp [mem_scalarGraph, funext_iff, Unique.forall_iff])⟩
  have val x : onMod a x = scalar t x := Op.rel_graph (v := fun _ => x) (w := fun _ => _) |>.1 (by rw [graph_onMod, h]; exact mem_scalarGraph.2 rfl)
  obtain ⟨b, u, k⟩ := Op.exists_unit (Θ := a.graph) ⟨⟨⊤, by simp [(Op.exists_graph.1 ⟨a, rfl⟩).1]⟩,
    e (by ext x; rw [h, Hom.map_map, mem_map_snd]; simpa [Lin.Sub.Rel, mem_scalarGraph] using ⟨fun _ => (scalar t).symm (x ()), by simp⟩),
    e (by ext; simp [h, mem_scalarGraph, funext_iff, Unique.forall_iff]; aesop), e (by ext; simp [h, mem_scalarGraph, funext_iff, Unique.forall_iff]; grind [(scalar (K := K) t).map_eq_zero_iff])⟩
  have inj {a b : Op K} (h : a.graph = b.graph) : a = b := Op.ext fun x => Op.rel_graph (v := fun _ => x) (w := fun _ => b x) |>.1 (h ▸ Op.rel_graph.2 rfl)
  exact ⟨a, inj k ▸ u, fun g => inj (by rw [Op.graph_smul, h, perm_scalarGraph]), val⟩

theorem exists_valuation {E : Type} [CField E] {ψ : OpsIn E K} (onto : Surjective ψ) (const : ∀ c ∈ consts E, ∃ b, QuaternionForms.HasValue (red (K := K)).toSpec (ψ c) b) :
    ∃ v : E → EReal, QuaternionForms.IsValuation v ∧ ∀ {a} {t : ℝ}, t ≤ v a → Sends t (ψ a) := by
  obtain ⟨R, _, z, χ, h, -⟩ := QuaternionForms.Special.exists_of_point ψ red const
  have (t : ℝ) : ∃ τ : E, IsUnit τ ∧ (∀ g : Equiv.Perm Site, g • τ = τ) ∧ ∀ x, onMod (ψ τ) x = scalar t x := by
    obtain ⟨a, u, f, e⟩ := exists_power K t
    obtain ⟨a, rfl⟩ := onto a
    exact ⟨a, (QuaternionForms.SpecialPoints.isUnit_map ψ).1 u, fun g => QuaternionForms.SpecialPoints.injective ψ (by simp [f]), e⟩
  choose τ unit fix val using this
  have ball' r t x : (fun _ : Unit => onMod (ψ (τ t)) x) ∈ (ball (r + t) : K.Mod _) ↔ (fun _ : Unit => x) ∈ (ball r : K.Mod _) := by
    rw [val, add_comm, ← twist_ball]; exact mem_twist
  have up t : Sends t (ψ (τ t)) := fun _ _ => (ball' ..).2
  have down t : Sends (-t) (ψ (Ring.inverse (τ t))) := fun r x m => (ball' _ t _).1 <| by
    rwa [← Op.mul_apply, ← map_mul, ← map_mul, Ring.mul_inverse_cancel _ (unit t), _root_.map_one, _root_.map_one, neg_add_cancel_right]
  let S : z.Scale := {
    Has s s' a := IsUnit a ∧ (∀ g : Equiv.Perm Site, g • a = a) ∧ Sends s (ψ a) ∧ Sends (-s') (ψ (Ring.inverse a))
    isUnit h := h.1
    smul g h := by rwa [h.2.1 g]
    mul := by
      rintro s s' t t' _ _ ⟨⟨a, rfl⟩, f, u, v⟩ ⟨⟨b, rfl⟩, f', u', v'⟩ -
      exact ⟨(a * b).isUnit, by simp [f, f'], by simpa [add_comm] using u.mul u', by rw [← Units.val_mul, Ring.inverse_unit]; simpa [add_comm] using v'.mul v⟩
    inverse := by
      rintro s s' _ ⟨⟨a, rfl⟩, f, u, v⟩
      refine ⟨by simp, fun g => ?_, v, by simpa⟩
      rw [Ring.inverse_unit]; exact Units.eq_inv_of_mul_eq_one_left (by rw [← f g, ← smul_mul']; simp)
    exists_has {s _} l := ⟨s, s, τ s, le_rfl, l.le, unit s, fix s, up s, down s⟩
    vanishes k p := let ⟨f, e⟩ := (h _ _).1 (k.2.2.1.value p); ⟨f, QuaternionForms.SpecialPoints.injective χ (by simp [e])⟩ }
  have has t : S.Has t t (τ t) := ⟨unit t, fix t, up t, down t⟩
  have apart (a : E) t : a ⫫ τ t := (Apart.of_fixed (fix t)).symm
  refine ⟨_, S.isValuation fun a => S.mem_tight.2 fun ε p => ?_, fun {a t} l => .of_lt fun s k => ?_⟩
  · have lim := tendsto_lead_atTop ((sub (ψ a).graph).relSymm.relImage (ball 0))
    rw [show span _ = (⊤ : K.Sub Unit) by ext x; simpa using ⟨fun _ => ψ a (x ()), rfl⟩] at lim
    obtain ⟨t, l⟩ := (lim.eventually_const_lt (sub_lt_self _ p)).exists
    refine ⟨_, _, _, has t, ?_⟩
    have : lead t ((sub (ψ a).graph).relSymm.relImage (ball 0)) ≤ (red (ψ (a * τ t)).graph).map .fst := by
      rw [← lead_lat _ le_rfl, ← lead_map _ inf_le_right, lead_zero, lead, ← fib_inf_ball]
      refine fib.mono fun x ⟨m, k⟩ => ?_
      have := (mem_twist (t := t)).2 m
      rw [twist_twist, add_neg_cancel, twist_zero, ← graph_onMod] at this
      obtain ⟨y, n, e⟩ := mem_relImage.1 this
      refine mem_map_fst.2 ⟨y, show (sub _).Rel x y by rw [← graph_onMod]; simpa [val] using e, mem_ball_iff.2 (Sum.rec (fun _ => k) fun _ => n)⟩
    have e := rk_map_fst_add (red (ψ (a * τ t)).graph)
    rw [Spec.rk_eq, Op.rk_graph] at e
    rw [rk_top, Nat.card_unique, Nat.cast_one] at l
    rw [h.pol_eq]; linarith [rk_mono this]
  obtain ⟨_, ⟨r, m, rfl⟩, lt⟩ := lt_sSup_iff.1 ((EReal.coe_lt_coe k).trans_le l)
  have := (Sends.of_value (h.hasValue (m _ _ _ (has (-s)) (by simpa using lt) (apart ..)))).mul (down (-s))
  rwa [← map_mul, Ring.mul_inverse_cancel_right _ _ (unit _), neg_neg, add_zero] at this

variable {E : Type} [VField E] {ψ : OpsIn E K} (sends : ∀ {a} {t : ℝ}, t ≤ QuaternionForms.v a → Sends t (ψ a)) {i : SitedFieldEmbedding K (lin E)} (graph : ∀ a, i (ψ a).graph = (toOp E a).graph)
  {e : Matrix ι ι E}

include sends in
theorem act_mem (l : t ≤ QuaternionForms.Mx.v e) {x} (m : x ∈ (ball s : K.Mod ι)) : act (onMod.comp ψ.toRingHom) e x ∈ (ball (s + t) : K.Mod ι) := mem_ball_iff.2 fun k => by
  convert sum_mem (t := .univ) fun j _ => sends (QuaternionForms.Mx.le_v.1 l k j) (mem_ball_iff.1 m j); simp [act]

include graph in
theorem exists_of_isProj {Z} (h : Contact.IsProj Z e) : ∃ X, i X = Z ∧ ∀ x, x ∈ sub X ↔ act (onMod.comp ψ.toRingHom) e x = x := by
  classical
  have idem := (IsIdempotentElem.one_sub h.idem).eq
  refine ⟨null ψ.toRingHom (1 - e), (QuaternionForms.SpecialPoints.value_null _ (toOp E).toRingHom (x := i.toPoint.toSpec) graph idem).trans ?_, fun x => ?_⟩
  · ext x; rw [QuaternionForms.SpecialPoints.mem_null, QuaternionForms.SpecialPoints.act_sub, QuaternionForms.SpecialPoints.act_one, sub_eq_zero]
    exact ⟨fun k => k ▸ h.mem x, fun m => (h.fix m).symm⟩
  rw [show sub (null ψ.toRingHom (1 - e)) = null (onMod.comp ψ.toRingHom) (1 - e) by
    generalize 1 - e = p; simp [null, Op.null, graph_onMod], QuaternionForms.SpecialPoints.mem_null, QuaternionForms.SpecialPoints.act_sub,
    QuaternionForms.SpecialPoints.act_one, sub_eq_zero, eq_comm]

include sends graph in
open QuaternionForms.SpecialPoints (act_mul act_sub) in
theorem excess_reduction_eq_excMod (θ) (X Y : K.Sub ι) : exc (Contact.red θ (i X)) (Contact.red θ (i Y)) = excMod θ X Y := by
  have proj (X : K.Sub ι) : ∃ e, Contact.IsProj (i X) e ∧ ∀ x, x ∈ sub X ↔ act (onMod.comp ψ.toRingHom) e x = x := (Contact.exists_isProj _).imp fun e h =>
    let ⟨_, a, b⟩ := exists_of_isProj graph h; ⟨h, dist_eq_zero.1 ((i.dist_eq ..).symm.trans (dist_eq_zero.2 a)) ▸ b⟩
  obtain ⟨e, he, mX⟩ := proj X
  obtain ⟨f, hf, mY⟩ := proj Y
  have int {e : Matrix ι ι E} (l : 0 ≤ QuaternionForms.Mx.v e) {s : ℝ} {x} (m : x ∈ (ball s : K.Mod ι)) : act (onMod.comp ψ.toRingHom) e x ∈ (ball s : K.Mod ι) :=
    add_zero s ▸ act_mem (x := x) sends (t := 0) l m
  classical
  obtain ⟨_, hg⟩ := Contact.exists_isProj_of_idem (e := 1 - f) (QuaternionForms.Mx.le_v_sub (QuaternionForms.Mx.le_v.2 fun _ _ => by rw [Matrix.one_apply]; split <;> simp) hf.int) (IsIdempotentElem.one_sub hf.idem)
  obtain ⟨C, -, mC⟩ := exists_of_isProj graph hg
  simp only [act_sub, QuaternionForms.SpecialPoints.act_one, sub_eq_self] at mC
  have inY x := (mY (act (onMod.comp ψ.toRingHom) f x)).2 (by rw [← act_mul, hf.idem])
  obtain ⟨N, mN⟩ : ∃ N : K.Mod ι, ∀ x, x ∈ N ↔ ∃ u ∈ (ball 0 : K.Mod ι), act (onMod.comp ψ.toRingHom) (e - f * e) u = x := by
    refine ⟨(lat X ⊔ sub Y) ⊓ sub C, fun x => ⟨fun ⟨m, k⟩ => ?_, ?_⟩⟩ <;> simp only [act_sub, act_mul]
    · obtain ⟨u, a, y, b, rfl⟩ := mem_sup.1 m
      have k := (mC _).1 k
      rw [map_add, (mY y).1 b] at k
      exact ⟨u, a.2, by rw [(mX u).1 a.1, eq_neg_of_add_eq_zero_left k, sub_neg_eq_add]⟩
    rintro ⟨u, m, rfl⟩
    exact ⟨mem_sup.2 ⟨_, ⟨(mX _).2 (by rw [← act_mul, he.idem]), int he.int m⟩, _, neg_mem (inY _), (sub_eq_add_neg ..).symm⟩, (mC _).2 (by rw [map_sub, (mY _).1 (inY _), sub_self])⟩
  have small : N ≤ ball 0 := fun x k => by
    obtain ⟨u, m, rfl⟩ := (mN x).1 k
    rw [act_sub, act_mul]; exact sub_mem (int he.int m) (int hf.int (int he.int m))
  have sup : lat X ⊔ sub Y = N ⊔ sub Y := le_antisymm
    (sup_le (fun x m => mem_sup.2 ⟨_, (mN _).2 ⟨x, m.2, rfl⟩, _, inY x, by rw [act_sub, act_mul, (mX x).1 m.1, sub_add_cancel]⟩) le_sup_right)
    (sup_le (fun x k => by
      obtain ⟨u, m, rfl⟩ := (mN x).1 k
      rw [act_sub, act_mul]
      exact mem_sup.2 ⟨_, ⟨(mX _).2 (by rw [← act_mul, he.idem]), int he.int m⟩, _, neg_mem (inY _), (sub_eq_add_neg ..).symm⟩) le_sup_right)
  have inf : N ⊓ (sub Y ⊔ ball θ) = N ⊓ ball θ := le_antisymm (fun x ⟨m, k⟩ => ⟨m, by
    obtain ⟨u, -, q⟩ := (mN x).1 m
    have z : act (onMod.comp ψ.toRingHom) f x = 0 := by rw [← q, act_sub, act_mul, map_sub, (mY _).1 (inY _), sub_self]
    obtain ⟨y, a, w, b, rfl⟩ := mem_sup.1 k
    rw [map_add, (mY y).1 a] at z
    rw [eq_neg_of_add_eq_zero_left z]; exact (add_mem (neg_mem (int hf.int b)) b : _ ∈ (ball θ : K.Mod ι))⟩) (inf_le_inf_left _ le_sup_right)
  have key s : QuaternionForms.Mx.rks s (e - f * e) ≤ rk (lead s N) ∧ ∀ t < s, rk (lead t N) ≤ QuaternionForms.Mx.rks s (e - f * e) := by
    generalize e - f * e = a at mN
    obtain ⟨q, h⟩ := QuaternionForms.Mx.exists_splits s a
    obtain ⟨_, p⟩ := Contact.exists_isProj_of_idem h.left h.idem_left
    obtain ⟨Z, rfl, mZ⟩ := exists_of_isProj graph p
    have : QuaternionForms.Mx.rks s a = rk (red Z) := by
      rw [Spec.rk_eq, ← i.rk_eq, p.rk_eq, ← h.rank_left, QuaternionForms.Mx.lenTo, setIntegral_congr_fun measurableSet_Ioc (g := fun _ => Fintype.card ι - QuaternionForms.Mx.rk (a * q))
        fun r m => congrArg (_ - ·) (QuaternionForms.Mx.Splits.rank (q := a * q) ⟨by rw [h.idem_left, h.idem_left], h.idem_left.symm ▸ h.left, h.idem_left.symm ▸ h.left,
          le_trans (by simpa using m.1.le) h.left, by rw [h.idem_left, h.idem_left]; simp⟩).symm]
      simp
    rw [this]
    refine ⟨rk_mono ?_, fun t l => rk_mono ((lead_le_of_le_sup_ball (fun x k => ?_) l).trans (lead_sub t Z).le)⟩
    · rw [← lead_sub s, ← lead_inf_ball _ le_rfl]
      exact lead_mono le_rfl fun x m => (mN x).2 ⟨_, add_neg_cancel s ▸ act_mem sends h.inv m.2, by rw [← act_mul, (mZ x).1 m.1]⟩
    obtain ⟨u, m, rfl⟩ := (mN x).1 k
    exact mem_sup.2 ⟨act _ (a * q * a) u, (mZ _).2 (by rw [← act_mul, ← Matrix.mul_assoc, h.idem_left]), _, zero_add s ▸ act_mem sends h.rest m, by rw [act_sub, add_sub_cancel]⟩
  have mono : Monotone (QuaternionForms.Mx.rks · (e - f * e)) := monotone_iff_forall_lt.2 fun s t l => (key s).1.trans ((key t).2 s l)
  rw [excMod, ← len_sup, ← sup_assoc, sup, sup_assoc, len_sup, ← len_inf, inf, len_inf, len_ball small θ.2.le, he.excess_reduction_eq_card_sub hf, QuaternionForms.Mx.lenTo,
    ← intervalIntegral.integral_of_le θ.2.le, intervalIntegral.integral_sub (by simp) mono.intervalIntegrable,
    intervalIntegral.integral_congr_ae (f := (QuaternionForms.Mx.rks · (e - f * e))) ((mono.countable_not_continuousAt.ae_notMem volume).mono fun t c _ => (key t).1.antisymm
      (ge_of_tendsto (x := 𝓝[>] t) ((not_not.1 c).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun s => (key s).2 t)))]
  simp [sub_div, θ.2.ne']

end FormsAsCovers.Blur.Gauss.Bridge
