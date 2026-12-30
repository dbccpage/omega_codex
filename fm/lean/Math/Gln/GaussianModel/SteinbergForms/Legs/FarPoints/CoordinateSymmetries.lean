import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.ShimuraReciprocity
import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.GenericPoint

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM SteinbergForms.Legs Lin.Sub
open SteinbergForms.Theta (Config Family Pattern HaveSameType formula)

namespace Legs
variable {K : Lin} [Tensor K] {α : Type} {δ : ℝ}

theorem excess_formula_le {n m a : ℕ} {Q Q' : Fin n → K.Sub Unit} {Y Y' : Fin a → K.Sub Unit} (X : Fin n × Fin m → _) (q : ∀ k, exc (Q k) (Q' k) ≤ δ)
    (y : ∀ j, exc (Y j) (Y' j) ≤ δ) : exc (formula Q Y X) (formula Q' Y' X) ≤ n * (m * (a * δ) + δ) := by
  have meet {n} {A B : Fin n → K.Sub Unit} {δ} (h : ∀ k, exc (A k) (B k) ≤ δ) : exc (inter A) (inter B) ≤ n * δ := by
    rw [show inter B = Finset.univ.inf B by ext; simp]
    exact (Maass.Legs.Square.excess_finsetInf_subspace_le ..).trans ((Finset.sum_le_sum fun k _ => (excess_mono₃ (fun x m => by simp_all) le_rfl).trans (h k)).trans (by simp))
  refine (Finset.apply_sup_le_sum (f := (exc · (formula Q' Y' X))) (by simp [exc]) (excess_sup_le₂ ..) _).trans
    ((Finset.sum_le_card_nsmul _ _ (m * (a * δ) + δ) fun k i => (excess_mono₃ le_rfl (Finset.le_sup i)).trans ?_).trans (by simp [mul_add]))
  exact (excess_inf_inf ..).trans (add_le_add (meet fun _ => (excess_sup_right_le ..).trans (meet fun j => by grw [excess_sup_sup, excess_self₃, zero_add, y])) (q k))

theorem value_mem_overfield [Complete K] {k : SubField K} (r : k.Rich) {p : Pattern K α} (h : p.In k.toClass) {x d c} (reg : p.Regular x d c) : old k (p.value x) :=
  exchangeable_of_dist_turn_perm_lt fun g ε e => by
    replace e : 0 < ε / 4 := by positivity
    obtain ⟨n, _, m, ν, w⟩ := p.exists_precise d reg.pos e
    obtain ⟨δ, pos, l⟩ := exists_pos_mul_lt e (n * (m * p.n + 1))
    obtain ⟨Θ, mem, -, pack, near⟩ := r.exists_swap_family (X := Sum.elim (p.slots n) p.mark) (fun a => Nullstellensatz.Constants.le_baseConstants_of_swaps r.swaps (by cases a; exacts [h.label _, h.mark _])) g
      Set.countable_empty (by simp) pos
    obtain ⟨S, s, a⟩ := p.exists_on
    obtain ⟨S', s', b⟩ := (p.move g).exists_on
    obtain ⟨T, t, o⟩ := HasLim.exists_on fun _ : Unit => Θ
    obtain ⟨u, apart, off⟩ := Config.exists_apart (fun b : Fin n × Fin m => x (p.degree + p.param b.1)) (s.union (s'.union t))
    simp only [Set.disjoint_union_right] at off
    have h₁ := w.dist_lt reg apart a fun b => (off b).1
    have h₂ := Pattern.Precise.dist_lt (p := p.move g) w (reg.move g) apart b fun b => (off b).2.1
    have fix b a : turnEmb pack (perm (u b) ((p.config x (p.param b.1) ν).ker a)) = _ :=
      turnEmb_of_indep _ (On.indep_compl (((p.config x (p.param b.1) ν).move (u b)).on a) (On.mono (o ()) (off b).2.2.subset_compl_left))
    rw [← (turnEmb pack).dist_eq, Theta.map_formula] at h₁
    simp only [fix] at h₁; simp only [turnEmb_apply] at h₁
    refine ⟨Θ, mem, ?_⟩
    rw [p.perm_value]; rw [dist_comm] at h₁
    refine (dist_triangle4 ..).trans_lt ((add_lt_add (add_lt_add_of_lt_of_le h₁ ((dist_eq_excess_add_excess ..).trans_le (add_le_add
      (excess_formula_le _ (fun k => (excess_le_dist₂ ..).trans (near (.inl k)).le) fun k => (excess_le_dist₂ ..).trans (near (.inr k)).le)
      (excess_formula_le _ (fun k => (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (near (.inl k)).le))
        fun k => (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (near (.inr k)).le))))) h₂).trans_le (by linarith))

variable {L : Lin} [World L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι]

variable (N) in
def actEmb (u : Z × Z) : SitedFieldEmbedding (LegField N) (LegField N) := ((legs N).act u).after (.id _) (by simp)

theorem actEmb_apply (u) (X : (LegField N).Sub ι) : actEmb N u X = (legs N).act u X := by simp [actEmb]

theorem actEmb_const (u) : (actEmb N u).comp (const N) = const N := SitedFieldEmbedding.ext fun _ _ X =>
  have n := (constants L).incl_mem X; (act_fst _ u (N.act.constants_le n)).trans (congrArg _ (N.act.const _ n))

theorem act_emb [Complete K] (E : Legs N K) (u) (X : (LegField N).Sub ι) : E.act u (E.emb X) = E.emb ((legs N).act u X) :=
  (legs N).ext ((E.act u).comp (E.emb.toPartialFieldEmb ⊤) fun _ _ X _ => E.range_emb.le (SitedFieldEmbedding.range_self _ X)) (E.emb.compPartialFieldEmb ((legs N).act u)) le_top le_rfl
    (fun _ _ _ x => by simp [x]) (by simp)
end Legs

namespace TrueCover
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) (x : CM.Special) (p : NeutralPattern O)

theorem distant_ratio (g) : ∀ᶠ y in C.distant, 1 ≤ modulus (y.g * g) :=
  (((Real.tendsto_exp_atTop.comp (tendsto_comap.comp tendsto_comap)).atTop_mul_const (modulus_pos g)).eventually_ge_atTop 1).mono fun y h => by
    simpa [SteinbergRankThree.Artin.pos_eq _ (C.mem_pairs.1 y.mem), pos_det, Real.exp_log (modulus_pos _)] using h

variable {C} in
def FarPoint.move (y : C.FarPoint) (φ : C.pairs) : C.FarPoint := ⟨y.g * φ.1.2⁻¹, y.frame, φ.1.1 * y.z, by simpa [Prod.mul_def] using mul_mem φ.2 y.mem⟩

theorem tendsto_move (φ) : Tendsto (FarPoint.move · φ) C.distant C.distant :=
  tendsto_comap_iff.2 (((tendsto_mul_remote φ.1.1 1).comp tendsto_comap).congr fun _ => mul_one _)

variable [Claims O.W] [C.Large]

theorem ultra_le : ↑(Ultrafilter.of C.generic) ≤ C.distant := (Ultrafilter.of_le C.generic).trans inf_le_left

theorem tendsto_generic (T) : Tendsto (·.count T) C.generic (𝓝 (C.genericCount T)) := tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ T))

theorem genericCount_move (s) (φ : C.pairs) (T : C.Test) :
    C.genericCount ((T.map (actEmb C.N (C.Z.real s, φ.1.1 * C.Z.real s))).relabel fun l => (φ.1.2⁻¹ * l.1, l.2 + s)) = C.genericCount T := by
  set U : C.Test := (T.map _).relabel _
  have key {f : C.FarPoint → C.FarPoint} (h : Tendsto f C.generic C.distant) {r} :
      Tendsto (fun y => (f y).count U) C.generic (𝓝 r) ↔ Tendsto (fun y => ((f y).move φ).count T) C.generic (𝓝 r) := by
    refine (tendsto_countAt_iff U (tendsto_comap.comp h) (Y := fun y a => C.N.act (C.Z.real s) (germ (T.mark a) (φ.1.1 * (f y).z))) fun a => ?_).trans
      (tendsto_congr fun y => ?_)
    · have := (tends_germ (T.mark a) (tendsto_comap.comp ((C.tendsto_move φ).comp h))).act (C.Z.real s, φ.1.1 * C.Z.real s) (.of_forall fun _ => germ_mem ..)
      rw [← actEmb_apply] at this
      convert! this using 2
      simp [FarPoint.move, mul_assoc, ← C.Z.real_comm s (f _).z]
    have := (isPoint_testConfiguration T (g := (f y).g * φ.1.2⁻¹) (B := (f y).frame) (.inl rfl) (by simp)).count_act (fun a => germ_mem (T.mark a) (φ.1.1 * (f y).z)) 1 0 (C.Z.real s)
    simp only [testConfiguration, C.gal_real, inv_one, mul_one, zero_add, add_zero, Flow.pos_real, mul_assoc, Theta.Test.config] at this
    simpa only [U, FarPoint.count, FarPoint.move, Theta.Test.countAt, Theta.Test.config, Theta.Test.relabel, Theta.Test.map, CM.far, mul_assoc] using this
  have le {f : C.FarPoint → C.FarPoint} (h : Tendsto f C.generic C.distant) {T r} (t : Tendsto (fun y => (f y).count T) C.generic (𝓝 r)) : C.genericCount T ≤ r :=
    le_of_forall_lt_imp_le_of_dense fun _ l => ge_of_tendsto t ((h.eventually (C.lt_count T l)).mono fun _ => le_of_lt)
  have far φ : Tendsto (FarPoint.move · φ) C.generic C.distant := (C.tendsto_move φ).mono_left inf_le_left
  exact (le (far φ⁻¹) ((key (far φ⁻¹)).2 (by simpa [FarPoint.move] using C.tendsto_generic T))).antisymm (le (far φ) ((key (f := id) inf_le_left).1 (C.tendsto_generic U)))

theorem tendsto_genericAt {h} (e : det h = 1) : Tendsto (· * h) (C.genericAt x) (C.genericAt x) := tendsto_iInf.2 fun T => tendsto_comap_iff.2 <| by
  have := C.genericCount_move 0 ⟨(1, h⁻¹), by simpa [mem_pairs, e] using! one_mem _⟩ T
  rw [show actEmb C.N _ = .id _ from SitedFieldEmbedding.ext fun _ _ X => by simpa using! (legs C.N).act.one_apply (X := X) (by simp)] at this
  rw [← this]
  have lim U : Tendsto (C.cmCount x · U) (C.genericAt x) (𝓝 (C.genericCount U)) := tendsto_comap.mono_left (iInf_le _ U)
  refine (lim _).congr fun g => ?_
  simp only [cmCount, Function.comp, Theta.Test.countAt, Theta.Test.config, Theta.Test.relabel, Theta.Test.map, CM.far, inv_inv, mul_assoc, add_zero, SitedFieldEmbedding.id_apply]

theorem count_farFamily (T : C.Test) : T.count C.farLegs.emb C.farFamily = C.genericCount T :=
  tendsto_nhds_unique (tendsto_countAt T _ fun y : C.FarPoint => far O.W y.g y.frame) ((C.tendsto_generic T).mono_left (Ultrafilter.of_le _))

theorem regular_farFamily : ∃ d c, ∀ (p : NeutralPattern O) l, ((p.map (Legs.const C.N)).map C.farLegs.emb).Regular (C.farFamily l) d c :=
  let ⟨d, c, _, reg⟩ := CM.exists_regular O.W
  ⟨d, c, fun _ l => (value_ultralimit₂ C.N _ (((C.distant_ratio l.1).filter_mono C.ultra_le).mono fun _ h => reg (.inl rfl) (by simp) h ..)).1⟩

theorem value_farFamily (l) : ((p.map (Legs.const C.N)).map C.farLegs.emb).value (C.farFamily l) = C.farValue p l :=
  let ⟨_, _, _, reg⟩ := CM.exists_regular O.W
  (value_ultralimit₂ C.N _ (((C.distant_ratio l.1).filter_mono C.ultra_le).mono fun _ h => reg (.inl rfl) (by simp) h ..)).2

theorem farValue_from_base_field (l) : old C.farLegs.field (C.farValue p l) :=
  let ⟨_, _, reg⟩ := C.regular_farFamily
  C.value_farFamily p l ▸ value_mem_overfield C.farLegs.rich_field_legs ⟨fun _ => C.farLegs.range_emb.le (SitedFieldEmbedding.range_self ..), fun _ => C.farLegs.range_emb.le (SitedFieldEmbedding.range_self ..)⟩ (reg p l)

theorem continuous_farValue : Continuous (C.farValue p) := continuous_iff_continuousAt.2 fun l => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => by
  filter_upwards [((by fun_prop : Continuous fun k : CM.Label => (l.1⁻¹ * k.1, k.2 - l.2)).tendsto' l (1, 0) (by simp)).eventually (val_near p e)] with k h
  refine dist_ultralimit_le (Eventually.filter_mono C.ultra_le ?_)
  filter_upwards [C.distant_ratio l.1, C.distant_ratio k.1] with y a b
  simpa [mul_assoc, CM.far] using h _ y.frame l.2 a (by rwa [mul_assoc, mul_inv_cancel_left])

theorem farValue_congr {q l l'} (h : ∀ g B, p.val (far O.W g B l) = NeutralPattern.val q (far O.W g B l')) : C.farValue p l = C.farValue q l' := by simp only [farValue, h]

theorem sameType_farValue (s) {z h} (m : (z, h) ∈ C.pairs) : SameType (C.farLegs.act (C.Z.real s, z * C.Z.real s)) (fun q : NeutralPattern O × CM.Label => C.farValue q.1 q.2)
    fun q => C.farValue q.1 (h⁻¹ * q.2.1, q.2.2 + s) := by
  obtain ⟨d, c, reg⟩ := C.regular_farFamily
  have : HaveSameType C.farLegs.emb (C.farLegs.emb.comp (actEmb C.N (C.Z.real s, z * C.Z.real s))) C.farFamily fun l => C.farFamily (h⁻¹ * l.1, l.2 + s) := fun T => by
    rw [count_farFamily, ← C.genericCount_move s ⟨_, m⟩, ← count_farFamily, Theta.Test.count_relabel, Theta.Test.map_count]
  have := this.sameType (fun q : NeutralPattern O × CM.Label => q.1.map (Legs.const C.N)) (·.2) fun q => ⟨d, c, reg ..⟩
  have e (p : NeutralPattern O) u : (p.map (Legs.const C.N)).map (C.farLegs.emb.comp (actEmb C.N u)) = (p.map (Legs.const C.N)).map C.farLegs.emb := by
    rw [← Pattern.map_map, p.map_map, actEmb_const]
  simp only [e, value_farFamily] at this
  intro α _ p g K k
  obtain ⟨K, -, rfl⟩ := C.farLegs.range_emb.ge k
  simpa [act_emb, actEmb_apply] using this p g _ (C.farLegs.emb.range_self K)

theorem tendsToType_cmValue : TendsToType (C.genericAt x) (fun _ => C.farLegs.emb.invOn) (fun g (q : NeutralPattern O × CM.Label) => C.cmValue x q.1 (g * q.2.1, q.2.2))
    fun q => C.farValue q.1 q.2 := fun α _ π q K k => (tendsto_iff_ultrafilter ..).2 fun 𝒰 u => by
  obtain ⟨K, -, rfl⟩ := k
  obtain ⟨𝒱, v⟩ := Ultrafilter.exists_le (C.along x.emb)
  have far := (C.along_le _).mono_left v
  obtain ⟨d, c, -, reg⟩ := CM.exists_regular O.W
  obtain ⟨_, _, reg'⟩ := C.regular_farFamily
  let j := (ultra C.N 𝒱 _ far).emb
  let X g l := Family.ulim 𝒱 fun y => CM.far O.W (x.idele y.2 * g) x.frame l
  have val g (p : NeutralPattern O) l := value_ultralimit₂ C.N far (p := p) (x := fun y => CM.far O.W (x.idele y.2 * g) x.frame l)
    (v ((C.along_ratio x (g * l.1)).mono fun _ h => reg (.inl rfl) (by simp) (by rwa [mul_assoc]) ..))
  have s : HaveSameType C.farLegs.emb (.ulim 𝒰 fun _ => j) C.farFamily fun l => .ulim 𝒰 (X · l) := fun T => by
    rw [count_farFamily]
    exact tendsto_nhds_unique ((tendsto_comap.mono_left (u.trans (iInf_le _ T))).congr fun g =>
      tendsto_nhds_unique ((C.tendsto_cmCount x g T).mono_left v) (tendsto_countAt T far _)) (T.tendsto_count (fun _ => j) (x := X) fun _ => Family.isLimit_ultralimit _)
  have e (p : NeutralPattern O) l : ((p.map (Legs.const C.N)).map (.ulim 𝒰 fun _ => j)).value (.ulim 𝒰 (X · l)) = ulim 𝒰 fun g => ((p.map (Legs.const C.N)).map j).value (X g l) :=
    (Family.isLimit_ultralimit _).value (.of_forall fun g => (val g p l).1)
  have eq g (p : NeutralPattern O) l : ((p.map (Legs.const C.N)).map j).value (X g l) = j (C.cmValue x p (g * l.1, l.2)) := (val g p l).2.trans <|
    Tends.ultralimit_eq_emb (by simpa only [CM.far, mul_assoc] using! (C.tends_cmValue x p (g * l.1, l.2)).comp (e := id) v) far
  have := s.sameType (fun q : NeutralPattern O × CM.Label => q.1.map (Legs.const C.N)) (·.2) (fun q => ⟨_, _, reg' ..⟩) π q _ (C.farLegs.emb.range_self K)
  simp only [value_farFamily, e, SitedFieldEmbedding.transfer_apply] at this
  convert tendsto_rk_ultralimit 𝒰 fun g => blockOf (fun q : NeutralPattern O × CM.Label => ((q.1.map (Legs.const C.N)).map j).value (X g q.2)) π q ⊓ j K using 2 with g
  · simp only [eq]; rw [← j.rk_eq]; simp [blockOf]
  · exact this.symm.trans (by simp [blockOf, -Pattern.map_map])

end TrueCover
end SteinbergForms
