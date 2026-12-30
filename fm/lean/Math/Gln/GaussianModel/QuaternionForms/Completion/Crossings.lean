import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Theorems
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Orbit
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Lemmas

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Translations
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries Pointwise
variable {L E : Type} [CField L] [VField E] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {V Ω : Set (RankType (Entire L))} {Γ : Ideals α}
  {P : Profile Z} {J : RIdeal (Entire L)} {T : Line L} {d : ℕ → Entire L} {a : Entire L}

namespace Crossing

structure IsIdeal (J : RIdeal (Entire L)) : Prop where
  mul (r) {a} : a ∈ J → r * a ∈ J
  ne : J ≠ ⊥
  countable : ∃ s : ℕ → Entire L, (∀ n, s n ∈ J) ∧ J ≤ hull (entire L).ofConst (⨆ n, img (s n))

theorem exists_dvd {b} (m : a ∈ J) (n : b ∈ J) : ∃ d ∈ J, d ∣ a ∧ d ∣ b :=
  let ⟨u, w, p, q, e, f, _⟩ := Orders.exists_gcd a b; ⟨_, add_mem (J.mul_mem m u) (J.mul_mem n w), ⟨p, e⟩, q, f⟩

theorem exists_conj (g : 𝔖) (a : Entire L) : ∃ θ : (Entire L)ˣ, g • a = θ * a * ↑θ⁻¹ :=
  let ⟨_, u, _, e⟩ := HasConst.serves (Entire L) g ∅ (fun _ => a) countable_empty (by simp)
  ⟨u.unit, Units.eq_mul_inv_iff_mul_eq _ |>.2 (e 0).symm⟩

theorem seriesRank_mul_le (f g : (Const L)⟦X⟧) : SRk ⊤ (img (f * g)) ≤ SRk ⊤ (img f) + SRk ⊤ (img g) :=
  (Gauge.triangle _ _ (img f) _).trans (add_le_add le_rfl (by rw [Gauge.img_left]; exact Gauge.anti_right _ (img_le.2 (RIdeal.mem_colon.2 (self_mem_img _)))))

theorem seriesRank_act_smul_le (T : Line L) (g : 𝔖) (a) : SRk ⊤ (img (T.act (g • a))) ≤ SRk ⊤ (img (T.act a)) := by
  obtain ⟨θ, e⟩ := exists_conj g a
  have u (θ : (Entire L)ˣ) : IsUnit (T.act θ) := θ.isUnit.map T.act.toRingHom
  grw [e, map_mul, img_mul_unit (u _), map_mul, seriesRank_mul_le, img_unit (u _)]; simp

structure Spans (T : Line L) (J : RIdeal (Entire L)) (d : ℕ → Entire L) : Prop where
  mem (n) : d n ∈ J
  apart (n) : d n ⫫ T.act
  mono : Monotone fun n => img (d n)
  finite : SRk ⊤ (img (T.act (d 0))) ≠ ∞
  le : J ≤ hull (entire L).ofConst (⨆ n, img (d n))

namespace IsIdeal
variable (h : IsIdeal J)
include h

theorem smul (g : 𝔖) (m : a ∈ J) : g • a ∈ J := let ⟨_, e⟩ := exists_conj g a; e ▸ J.mul_mem (h.mul _ m) _

theorem exists_finite (T : Line L) : ∃ a ∈ J, SRk ⊤ (img (T.act a)) ≠ ∞ := by
  obtain ⟨a, m, u⟩ := exists_rank_one (entire L).serves (fun r _ => h.mul r) (isCompact_singleton (x := (entire L).incl.tp)) <| by
    obtain ⟨a, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.ne
    rintro _ rfl; exact ⟨a, m, norm_pos_iff.2 fun e => n (CSubring.Ty.ext e)⟩
  obtain ⟨g, p⟩ := exists_apart_copy a T.act
  obtain ⟨b, -, l, fin⟩ := T.finite (isUnit_iff_rank.2 (by simpa using u)) p one_pos
  replace m := h.smul g m
  generalize g • a = a at m l
  obtain ⟨p, o, pa, ⟨r, dv⟩, e, c, pe, ep⟩ := exists_entire_idem ((a : L) - b)
  lift p to Entire L using o; lift e to Const L using c
  obtain ⟨n, k⟩ := exists_lt_nsmul (a := ‖1 - e‖) (by
    have := norm_sub_norm_le 1 e; have := ep ▸ rank_mul_le_right (e : L) p; have := dv ▸ rank_mul_le_left _ r
    simp only [Const.rank_coe, norm_one] at *; linarith) 1
  obtain ⟨u, w, s⟩ := exists_compression (n := n) (x := 1 - e) (by simpa using k.le)
  let j := (entire L).ofConst
  obtain ⟨c, x⟩ := exists_entire_row fun i => ((j (u i) * ((1 - p) * b) : Entire L) : L)
  refine ⟨∑ i, j (u i) * ((1 - p) * b) * j (c i), sum_mem fun i _ => J.mul_mem (h.mul _ ?_) _, ne_top_of_le_ne_top ?_
    ((Gauge.anti_right _ fun f k => ?_).trans (Gauge.iInf_le_sum _ ⊤ fun i => (img (T.act b)).colon (T.act (j ((1 - e) * w i)))))⟩
  · convert h.mul (1 - p) m using 1; ext; push_cast; linear_combination (norm := noncomm_ring) pa
  · exact ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top fin (by rw [← Gauge.img_left]; exact Gauge.mono_left _ le_top)
  have q : (1 - p) * j (1 - e) = j (1 - e) := by ext; simp [j, mul_sub, sub_mul, pe]
  rw [show f = ∑ i, T.act (j (u i * (1 - e) * w i)) * f by rw [← Finset.sum_mul, ← map_sum, ← map_sum, s]; simp]
  refine sum_mem fun i _ => ?_
  obtain ⟨t, k⟩ := mem_img.1 (RIdeal.mem_colon.1 (Submodule.mem_iInf _ |>.1 k i))
  obtain ⟨y, o, x⟩ := x i
  rw [show j (u i * (1 - e) * w i) = j (u i) * (1 - p) * j ((1 - e) * w i) by simp only [map_mul, mul_assoc, ← mul_assoc (1 - p), q],
    map_mul T.act, mul_assoc, k, ← mul_assoc, ← map_mul, mul_assoc]
  refine mem_img.2 ((map_dvd T.act ⟨.mk y o, CSubring.Ty.ext (x.trans ?_)⟩).mul_right _)
  exact congrArg (· * y) (map_sum (entire L).incl (fun i => j (u i) * ((1 - p) * b) * j (c i)) _).symm

theorem exists_spans (T : Line L) : ∃ d, Spans T J d := by
  obtain ⟨s, ms, gen⟩ := h.countable
  obtain ⟨a, m, fin⟩ := h.exists_finite T
  choose! D mD l r using fun a b => exists_dvd (J := J) (a := a) (b := b)
  obtain ⟨d, rfl, succ⟩ : ∃ d : ℕ → Entire L, d 0 = a ∧ ∀ n, d (n + 1) = D (d n) (s n) := ⟨Nat.rec a fun n d => D d (s n), rfl, fun _ => rfl⟩
  have md n : d n ∈ J := by induction n <;> simp [*]
  obtain ⟨g, p⟩ := exists_apart_copy d T.act
  have dv {a b : Entire L} (x : a ∣ b) : img (g • b) ≤ img (g • a) := img_le_img.2 (map_dvd (MulSemiringAction.toRingHom 𝔖 _ g) x)
  refine ⟨g • d, fun n => h.smul g (md n), p.apply, monotone_nat_of_le_succ fun n => dv (succ n ▸ l _ _ (md n) (ms n)),
    ne_top_of_le_ne_top fin (seriesRank_act_smul_le ..), fun a m => ?_⟩
  rw [← smul_inv_smul g a]
  refine smul_mem_hull (gen (h.smul _ m)) g (RIdeal.copy_le.1 (le_trans ?_ le_hull))
  simp only [RIdeal.copy_iSup, RIdeal.copy_img]
  exact iSup_mono' fun n => ⟨n + 1, dv (succ n ▸ r _ _ (md n) (ms n))⟩

end IsIdeal

namespace Spans
variable (h : Spans T J d) (e : T.Parts)
include h

theorem seriesRank_push_eq_iSup (I : RIdeal (Const L)⟦X⟧) : SRk I (J.push T.act) = SRk I (⨆ n, img (T.act (d n))) := by
  refine le_antisymm (Gauge.anti_right _ (iSup_le fun n => img_le.2 (RIdeal.mem_push _ (h.mem n)))) ?_
  grw [Gauge.triangle _ _ (hull ((Series.constHom Unit (Const L)).comp (OpHom.id _).toNHom) (⨆ n, img (T.act (d n)))),
    SRk_hull_eq_zero (.id _) (J := ⨆ n, img (T.act (d n))) (Submodule.mem_iSup_of_mem 0 (self_mem_img _)) h.finite, add_zero]
  refine Gauge.anti_right _ <| (RIdeal.push_le _).2 fun f m ε p => ?_
  obtain ⟨a, k, q, u, t, r, x⟩ := h.le m ε p
  obtain ⟨g, p⟩ := exists_apart_copy q T.act
  obtain ⟨u, t, x⟩ := Small.through (p := g • q) ⟨q, u, t, le_rfl, x⟩ (by simp)
  refine ⟨T.act a, by simpa using RIdeal.mem_push T.act k, g • q, T.act u, T.act t, by simpa, ?_⟩
  rw [← map_sub, x, map_mul, map_mul, T.const _ p]; rfl

theorem iInf_order (V) : ⨅ n, e.order (d n) V = .ofReal T.unit * SRk (img (e V)) (J.push T.act) := by
  rw [h.seriesRank_push_eq_iSup, Gauge.iSup_right _ (Y := fun n => img (T.act (d n)))
    (Monotone.directed_le fun _ _ l => by simpa only [RIdeal.push_img] using RIdeal.push_mono T.act (h.mono l))
    (Gauge.ne_top_of_le _ h.finite le_top le_rfl), ENNReal.mul_iInf (by simp)]; rfl

theorem seriesRank_union {W} (m : MeasurableSet V) (n : MeasurableSet W) (k : Disjoint V W) :
    SRk (img (e (V ∪ W))) (J.push T.act) = SRk (img (e V)) (J.push T.act) + SRk (img (e W)) (J.push T.act) := by
  simpa [h.seriesRank_push_eq_iSup] using e.seriesRank_union₂ (.id _) (J := ⨆ n, img (T.act (d n)))
    (RIdeal.mem_stab_iSup fun n => by simpa using (e.commute W (h.apart n)).mem_stab) m n k

theorem seriesRank_eq_zero_of_rank_pos (i : IsIdeal J) (m : MeasurableSet V) (k : ∀ z ∈ V, ∃ a ∈ J, 0 < z.rank a) : SRk (img (e V)) (J.push T.act) = 0 := by
  refine le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ p => ?_)
  obtain ⟨ε, q, l⟩ := e.exists_delta (.id _) (RIdeal.mem_push T.act (h.mem 0)) h.finite p
  obtain ⟨K, u, c, t⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top T.fibre.spectrum _) q.ne'
  obtain ⟨a, n, r⟩ := exists_rank_one (entire L).serves (fun r _ => i.mul r) c fun z m => k z (u m)
  obtain ⟨g, p⟩ := exists_apart_copy a T.act
  have := e.order_eq_zero p c.measurableSet fun z m => by rw [← r z m]; obtain ⟨E, _, x, rfl⟩ := z.exists_eq_type; simp
  rw [← union_sdiff_cancel u, h.seriesRank_union e c.measurableSet (m.diff c.measurableSet) disjoint_sdiff_right]
  simpa using add_le_add ((Gauge.anti_right _ (img_le.2 (RIdeal.mem_push _ (i.smul g n)))).trans
    ((mul_eq_zero.1 this).resolve_left (by simp [T.unit_pos])).le) (l _ (m.diff c.measurableSet) t.le)

theorem antitone_len (x : Entire L →ᵣ 𝒪 E) : Antitone fun n => len (x (d n) : E) :=
  fun _ _ l => (𝒪.coe_divides.2 (map_dvd x (img_le_img.1 (h.mono l)))).len_le

theorem iInf_len (x : Entire L →ᵣ 𝒪 E) (fin : len (x (d 0) : E) ≠ ∞) : ⨅ n, len (x (d n) : E) = Len ⊤ (J.push x) := by
  have : J.push x = ⨆ a : J, img (x a) := le_antisymm ((RIdeal.push_le _).2 fun a m => Submodule.mem_iSup_of_mem ⟨a, m⟩ (self_mem_img _))
    (iSup_le fun a => img_le.2 (RIdeal.mem_push _ a.2))
  rw [this, Len.iSup_right (Y := fun a : J => img (x a)) (i := ⟨_, h.mem 0⟩) (fun a b : J => let ⟨d, m, l, r⟩ := exists_dvd a.2 b.2
    ⟨⟨d, m⟩, img_le_img.2 (map_dvd x l), img_le_img.2 (map_dvd x r)⟩) (by rwa [Len_top_img])]
  simp only [Len_top_img]
  refine le_antisymm (le_iInf fun f => ENNReal.le_of_forall_pos_le_add fun δ p _ => ?_) (le_iInf fun n => iInf_le_of_le ⟨_, h.mem n⟩ le_rfl)
  obtain ⟨ε, q, k⟩ := Orders.exists_len_le fin (ENNReal.coe_pos.2 p)
  obtain ⟨g, m, c, u, w, s, e⟩ := h.le f.2 ε q
  obtain ⟨n, m⟩ := (Submodule.mem_iSup_of_directed _ h.mono.directed_le).1 m
  refine iInf_le_of_le n (k _ (x g) _ ?_ (𝒪.coe_divides.2 (map_dvd x (mem_img.1 m))) (𝒪.coe_divides.2 (map_dvd x (img_le_img.1 (h.mono n.zero_le)))))
  rw [← 𝒪.coe_sub, ← map_sub, e, map_mul, map_mul]
  exact (rank_mul_le_mid ..).trans (((x.comp (entire L).ofConst).rank_coe_map c).trans_le s)

end Spans

theorem exists_rank_pos (Γ : Ideals α) {z} (h : z ∉ α.periodic (tsupport P)) : ∃ a ∈ Γ.of P (.id L) (.id L), 0 < z.rank a := by
  obtain ⟨E, _, x, rfl⟩ := z.exists_eq_type
  let y : Var (x.comp (entire L).ofConst) := ⟨x, fun _ => rfl⟩
  obtain ⟨f, m, n⟩ := Γ.exists_ne_zero (x := y) (y := y) (P := P) fun σ m e => h ⟨σ, m, fun a => by
    rw [RankType.rank_type_hom, map_sub, norm_sub_eq_zero_iff]; exact congrArg (· a) e.symm⟩
  exact ⟨_, RIdeal.mem_push _ m, by rwa [RankType.rank_type_hom, Var.map_pair x y y f (fun _ => rfl) fun _ => rfl, norm_pos_iff]⟩

theorem isIdeal (Γ : Ideals α) (h : 1 ∉ tsupport P) : IsIdeal (Γ.of P (.id L) (.id L)) where
  mul r _ m := RIdeal.mem_colon.1 <| (RIdeal.push_le _).2 (fun f m => RIdeal.mem_colon.2 <| by
    simpa [Ideals.of] using RIdeal.mem_push ((Var.id L).pair (.id L)) (Γ.mul_mem (Two.x L r) m)) m
  ne e := by
    simpa [e] using exists_rank_pos Γ (P := P) (z := (entire L).incl.tp) fun ⟨θ, m, k⟩ =>
      h (eq_one_of_ent (α := α) (fun a => CSubring.Ty.ext (by simpa [sub_eq_zero] using k a)) ▸ m)
  countable := by
    obtain ⟨s, m, l⟩ := Γ.countable P
    exact ⟨_, fun n => RIdeal.mem_push _ (m n), (RIdeal.push_le _).2 fun f m => map_mem_hull (l m) _ (by simp) fun a k =>
      le_hull (by simpa using RIdeal.mem_push ((Var.id L).pair (.id L)) k)⟩

theorem disjoint_orbit {o o' : α.Place} (h : ∀ σ : Z, σ • o ≠ o') : Disjoint o.orbit o'.orbit := by
  refine disjoint_range_iff.2 fun σ τ e => h (τ⁻¹ * σ) ?_
  rw [mul_smul, inv_smul_eq_iff]
  suffices (σ • o).z = (τ • o').z from Place.ext fun a => by rw [this]
  refine Special.ext_entire fun a m => ?_
  lift a to Entire L using m
  have := congrArg (·.rank (a - (entire L).ofConst (o'.z (α τ a)))) e
  simp only [RankType.rank_comap, Special.tp, RankType.rank_type_hom, map_sub] at this
  simpa [sub_eq_zero] using this

end Crossing

open Crossing in
theorem Chart.lintegral_eq_sum (T : Chart Γ κ Ω) (h : 1 ∉ tsupport P) {I : Type} {o : I → α.Place} (s : Finset I)
    (dis : Pairwise (Disjoint on fun i => (o i).orbit)) (sub : ∀ i ∈ s, (o i).orbit ⊆ Ω) (all : α.periodic (tsupport P) ⊆ ⋃ i ∈ s, (o i).orbit)
    {A : ∀ i, (o i).Germ} (n : ∀ i, (A i).Normal Γ) {w : I → Profile Z} (c : ∀ i, IsCut (o i).D (w i)) : ∫⁻ σ, .ofReal (P σ) ∂κ =
      ∑ i ∈ s, ∫⁻ σ, .ofReal (expo σ)⁻¹ * Len ⊤ (Γ.of P (α.move σ (A i).y) (α.move σ (A i).y)) ∂(w i).measure := by
  obtain ⟨e⟩ := T.nonempty_parts
  obtain ⟨d, sp⟩ := (isIdeal Γ h).exists_spans T.toLine
  have m i := (Orders.isCompact_orbit (o i)).measurableSet
  have ms (s : Finset I) := s.measurableSet_biUnion fun i _ => m i
  have sum (s : Finset I) : SRk (img (e (⋃ i ∈ s, (o i).orbit))) ((Γ.of P (.id L) (.id L)).push T.act) =
      ∑ i ∈ s, SRk (img (e (o i).orbit)) ((Γ.of P (.id L) (.id L)).push T.act) := by
    classical induction s using Finset.induction with
    | empty => simp [show e ∅ = 0 by simpa using e.add .empty .empty (by simp)]
    | insert i s k q =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert k, ← q]
      exact sp.seriesRank_union e (m i) (ms s) (by simpa using fun j x => dis (ne_of_mem_of_not_mem (s := s) (a := j) x k).symm)
  have := sp.seriesRank_union e (ms s) (ms s).compl disjoint_compl_right
  rw [sp.seriesRank_eq_zero_of_rank_pos e (isIdeal Γ h) (ms s).compl fun z k => exists_rank_pos Γ (mt (@all z) k), union_compl_self, e.univ, img_one, sum, add_zero] at this
  rw [← T.crossing h (all.trans (iUnion₂_subset sub)), ← Ideals.of, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i k => ?_
  have eq j : e.order (d j) (o i).orbit = ∫⁻ σ, .ofReal (expo σ)⁻¹ * len (α.move σ (A i).y (d j) : (A i).F) ∂(w i).measure := by
    simpa [Place.orbit] using T.order_eq e (sub i k) (n i) (c i) (sp.apart j) (m i) .rfl
  have meas j : Measurable fun σ : Z => .ofReal (expo σ)⁻¹ * len (α.move σ (A i).y (d j) : (A i).F) := .mul (by fun_prop) <| by
    simpa [comp_def] using (Pt.measurable_len (d j)).comp (Orders.continuous_tr (α := α) (A i).y.hom.pt).measurable
  have fin := (eq 0).symm.trans_ne (ENNReal.mul_ne_top (by simp) (Gauge.ne_top_of_le _ sp.finite le_top le_rfl))
  rw [← sp.iInf_order, iInf_congr eq, ← lintegral_iInf meas (fun _ _ l σ => mul_le_mul' le_rfl (sp.antitone_len _ l)) fin]
  refine lintegral_congr_ae ((ae_lt_top (meas 0) fin).mono fun σ l => ?_)
  dsimp only
  rw [← ENNReal.mul_iInf (by simp), sp.iInf_len _ (ENNReal.lt_top_of_mul_ne_top_right l.ne (by simp)).ne, Γ.push_of _ _ _ _ _ (fun _ => rfl) fun _ => rfl]

end QuaternionForms.Global
