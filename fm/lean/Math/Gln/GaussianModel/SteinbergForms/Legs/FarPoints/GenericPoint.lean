import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.TestsAtCMPoints
import Gln.GaussianModel.SteinbergForms.Legs.Points.HeckeNeighbours

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM
open GaussianFoundations.Ideles (pnorm primeClass)
open SteinbergRankThree (Origin)

variable {O : Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {ε : ℝ}

theorem neBot_of_least {X I : Type*} {l : Filter X} {f : X → I → ℝ} {r : I → ℝ} (lo : ∀ i, ∀ a < r i, ∀ᶠ x in l, a < f x i)
    (hi : ∀ s : Finset I, ∀ ε > 0, ∃ᶠ x in l, ∀ i ∈ s, f x i ≤ r i + ε) : (l ⊓ ⨅ i, comap (f · i) (𝓝 (r i))).NeBot := by
  classical
  have : (⨅ a : Finset I × ℕ, l ⊓ 𝓟 {x | ∀ i ∈ a.1, f x i ≤ r i + 1 / (a.2 + 1)}).NeBot := iInf_neBot_of_directed'
    (Antitone.directed_ge fun (a b : Finset I × ℕ) (h : a ≤ b) =>
      inf_le_inf_left _ (principal_mono.2 fun x k i m => (k i ((Prod.le_def.1 h).1 m)).trans (add_le_add le_rfl (Nat.one_div_le_one_div (Prod.le_def.1 h).2))))
    fun a => frequently_iff_neBot.1 (hi _ _ Nat.one_div_pos_of_nat)
  refine this.mono (le_inf (iInf_le_of_le (∅, 0) inf_le_left) (le_iInf fun i => tendsto_iff_comap.1 (tendsto_order.2
    ⟨fun a h => mem_iInf_of_mem (∅, 0) (mem_inf_of_left (lo i a h)), fun a h => ?_⟩)))
  obtain ⟨k, h⟩ := exists_nat_one_div_lt (sub_pos.2 h)
  exact mem_iInf_of_mem ({i}, k) (mem_inf_of_right fun x m => (m i (by simp)).trans_lt (by linarith))

theorem dense_many {Q : Twist C → Prop} (h : ∀ᶠ t in twisted C, Q t) (k : ℕ) {V : Set C.Z} {v} (m : V ∈ 𝓝 v) :
    ∀ᶠ z in remote C.Z, ∃ E : Finset Nat.Primes, E.card = k ∧ ∀ p ∈ E, ∃ t, t.P.p = p ∧ Q t ∧ z * t.u⁻¹ ∈ V := by
  induction k generalizing V v with
  | zero => simp
  | succ k ih =>
    obtain ⟨δ, n, p : 0 < δ⟩ := (((((C.Z.continuous_real.mul_const v).tendsto' 0 v (by simp)).eventually (eventually_mem_nhds_iff.2 m)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    obtain ⟨c, a, b⟩ := exists_between (show C.Z.pos v < C.Z.pos (C.Z.real δ * v) by simpa)
    filter_upwards [ih (inter_mem n ((C.Z.continuous_pos.tendsto _).eventually_const_lt b)), (tendsto_mul_remote v⁻¹ 1).eventually
      (dense_twisted h ((continuous_const_mul v).tendsto' 1 v (mul_one v) (inter_mem m ((C.Z.continuous_pos.tendsto _).eventually_lt_const a))))]
      with z ⟨E, card, all⟩ ⟨t, q, i⟩
    rw [Set.mem_preimage, mul_one, mul_assoc, mul_inv_cancel_left] at i
    refine ⟨E.cons t.P.p fun n => ?_, by rw [Finset.card_cons, card], Finset.forall_mem_cons .. |>.2 ⟨⟨t, rfl, q, i.1⟩, fun p n => (all p n).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩
    obtain ⟨s, e, -, -, l⟩ := all _ n
    simpa [e] using i.2.out.trans l

theorem exists_class_near [C.Usual] {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) {U : Set (Ideles.Class K)} (h : U ∈ 𝓝 1) : ∃ V ∈ 𝓝 (1 : C.Z),
    ∀ᶠ t in twisted C, ∀ z c, (z, c) ∈ (C.W.artin i).rel → z * t.u⁻¹ ∈ V → pnorm (t.P.under i) = t.P.p ∧ c / primeClass (t.P.under i) ∈ U := by
  obtain ⟨V, v, sub⟩ := exists_nhds_one_split h
  refine ⟨_, eventually_class (C.W.artin i) v, (Twist.artin i v).mono fun t a z c m ⟨d, o, n⟩ => ?_⟩
  exact (a (d⁻¹ * c) (by simpa using mul_mem (inv_mem n) m)).imp_right fun b => by simpa [← mul_div_assoc] using sub _ o _ b

variable [Datum]

theorem Prime.Serves.mono {P : Prime} {g} {Q R : (Full D)ˣ → Prop} (h : P.Serves g Q) (l : ∀ g, Q g → R g) : P.Serves g R :=
  h.imp fun _ => .imp_right (·.mono fun _ k γ e => l _ (k γ e))

end Legs

namespace TrueCover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM SteinbergForms.Legs
open GaussianFoundations.Ideles (pnorm primeClass)
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) (T : C.Test) {ε : ℝ}

instance : C.distant.NeBot := Tendsto.neBot (x := atTop) (f := fun t => ⟨(dilate (-t))⁻¹, 1, C.Z.real t, by simpa using C.real_mem_pairs t⟩)
  (tendsto_comap_iff.2 (tendsto_real_remote _))

theorem lt_count {a} (h : a < C.genericCount T) : ∀ᶠ y in C.distant, a < y.count T :=
  eventually_lt_of_lt_liminf h (isBoundedUnder_of ⟨0, fun _ => (countAt_mem ..).1⟩)

theorem lt_countAt {a} (h : a < C.genericCount T) : ∀ᶠ z in remote C.Z, ∀ g B, (z, g⁻¹) ∈ C.pairs → a < T.countAt (far O.W g B) z :=
  (eventually_comap.1 (C.lt_count T h)).mono fun z h g B m => h ⟨g, B, z, m⟩ rfl

theorem along_pairs (x : CM.Special) {g} (h : det g = 1) : ∀ᶠ y in C.along x.emb, (y.1, (x.idele y.2 * g)⁻¹) ∈ C.pairs :=
  ((tendsto_along _).eventually (mem_ends _)).mono fun y m => by
    simpa [mem_pairs, h, x.det_idele, x.emb_comp] using C.W.norm (algebraMap F x.K) m

variable {C} in
theorem FarPoint.rel (y y' : C.FarPoint) : (y.z⁻¹ * y'.z, det y.g / det y'.g) ∈ (C.W.artin baseFieldEmbedding₂).rel := by
  simpa [mem_pairs, div_eq_mul_inv] using mul_mem (inv_mem y.mem) y'.mem

variable [Claims O.W] [C.Usual]

theorem exists_lead (e : 0 < ε) : ∃ U ∈ 𝓝 1, ∃ V ∈ 𝓝 (1 : C.Z), ∀ᶠ y in C.distant, ∀ᶠ t in twisted C, ∀ z g B, y.z⁻¹ * z * t.u⁻¹ ∈ V →
    Leads U t.P y.g y.frame g B → T.countAt (far O.W g B) z ≤ y.count T + ε := by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨r, p, leg⟩ := countAt_near_leg T e
  have ratio : Tendsto (fun y : C.FarPoint => modulus y.g) C.distant atTop := (Real.tendsto_exp_atTop.comp (tendsto_comap.comp tendsto_comap)).congr fun y => by
    simp [SteinbergRankThree.Artin.pos_eq _ (C.mem_pairs.1 y.mem), pos_det, Real.exp_log (modulus_pos _)]
  refine ⟨_, countAt_near T (s := ∅) (by simp) e, _, Metric.ball_mem_nhds 1 p, ?_⟩
  filter_upwards [((eventually_twice leg).and (eventually_count_le T.mark e)).comap _,
    eventually_all.2 fun b => (ratio.atTop_mul_const (modulus_pos (T.label b).1)).eventually_ge_atTop 1] with y ⟨leg, le⟩ ratio
  filter_upwards [leg, le (precedes_testConfiguration T (g := y.g) fun b a => Claims.neighbour a y.frame (T.degree_pos b) (by simpa using ratio b))
    (isPoint_testConfiguration T (.inl rfl) (by simp))] with t leg le z g B d ⟨k, δ, u, near, n, eq⟩
  have h₁ : _ ≤ _ := le (k, _) n (isPoint_testConfiguration T (.inl rfl) (by simp))
  rw [testConfiguration_one, testConfiguration_one] at h₁
  replace h₁ : T.countAt (point O ∅ (k * y.g) (B * glQ δ⁻¹)) (y.z * t.u) ≤ y.count T + ε / 3 := h₁
  have h₂ := near (by simp) (k * y.g) (by simp) (B * glQ δ⁻¹) (y.z * t.u)
  rw [eq, countAt_congr T (y := far O.W g B) fun b => by unfold Legs.point; rw [mul_assoc]; exact family_unitOf O.W (T.degree_pos b) _ _ _ _ _] at h₂
  linarith [abs_le.1 (leg.2 z (by simpa [mul_assoc] using ((dist_mul_left y.z ..).trans (dist_mul_right _ _ t.u)).trans_lt d) (far O.W g B))]

theorem exists_direction (e : 0 < ε) : ∀ᶠ y in C.distant, ∃ B, T.countAt (far O.W y.g B) y.z ≤ C.genericCount T + ε := by
  obtain ⟨U, u, V, v, lead⟩ := C.exists_lead T (half_pos e)
  obtain ⟨X, x, hecke⟩ := exists_leads u
  obtain ⟨W, w, cls⟩ := exists_class_near (C := C) baseFieldEmbedding₂ x
  obtain ⟨y, l, lead⟩ := ((frequently_lt_of_liminf_lt (u := fun y : C.FarPoint => y.count T) (isCoboundedUnder_ge_of_le C.distant fun _ => (countAt_mem ..).2)
    (lt_add_of_pos_right (C.genericCount T) (half_pos e))).and_eventually lead).exists
  filter_upwards [((tendsto_mul_remote y.z⁻¹ 1).eventually (dense_twisted (lead.and (cls.and (Twist.tendsto_prime.eventually (hecke y.g y.frame))))
    (inter_mem v w))).comap _] with y' ⟨t, ⟨lead, cls, hecke⟩, m⟩
  rw [mul_one] at m
  obtain ⟨one, c⟩ := cls _ _ (y.rel y') m.2
  exact (hecke one _ c).imp fun B k => by linarith [lead _ _ B m.1 k]

theorem exists_primes (e : 0 < ε) (B) {S} (s : S ∈ Prime.large) (k : ℕ) : ∀ᶠ y in C.distant, ∃ E : Finset Nat.Primes, E.card = k ∧
    ∀ p ∈ E, ∃ P ∈ S, P.p = p ∧ P.Serves y.g fun g => T.countAt (far O.W g B) y.z ≤ C.genericCount T + ε := mem_iff_ultrafilter.2 fun 𝒰 l => by
  obtain ⟨U, u, V, v, lead⟩ := C.exists_lead T (half_pos e)
  obtain ⟨X, x, hecke⟩ := exists_serves u
  obtain ⟨W, w, cls⟩ := exists_class_near (C := C) baseFieldEmbedding₂ x
  obtain ⟨γ, ⟨-, m⟩, lim⟩ := (C.Z.isCompact_ker.inter_right (Subgroup.isClosed_of_isOpen _ (C.W.artin baseFieldEmbedding₂).isOpen_group)).ultrafilter_le_nhds
    (𝒰.map (C.Z.phase ·.z)) (le_principal_iff.2 (mem_map.2 (univ_mem' fun y =>
      ⟨C.Z.pos_phase _, mul_mem (C.real_mem_group ..) ((SteinbergRankThree.Artin.mem_group _).2 ⟨_, C.mem_pairs.1 y.mem⟩)⟩)))
  obtain ⟨c, m⟩ := (SteinbergRankThree.Artin.mem_group _).1 m
  obtain ⟨g, rfl⟩ := det_surjective c
  have far : Tendsto (fun t => C.Z.real t * γ) atTop (remote C.Z) := by simpa [Function.comp_def] using (tendsto_mul_remote 1 γ).comp (tendsto_real_remote _)
  obtain ⟨y, gal, le, lead⟩ : ∃ y : C.FarPoint, C.W.gal y.z = C.W.gal γ ∧ y.count T ≤ C.genericCount T + ε / 2 ∧ ∀ᶠ t in twisted C, ∀ z g B,
      y.z⁻¹ * z * t.u⁻¹ ∈ V → Leads U t.P y.g y.frame g B → T.countAt (CM.far O.W g B) z ≤ y.count T + ε / 2 := by
    obtain ⟨t, h⟩ := (far.eventually (eventually_comap.1 ((C.exists_direction T (half_pos e)).and lead))).exists
    have n : (C.Z.real t * γ, (dilate (-t) * g)⁻¹⁻¹) ∈ C.pairs := by simpa using mul_mem (C.real_mem_pairs t) (C.mem_pairs.2 m)
    obtain ⟨B, l⟩ := (h ⟨_, 1, _, n⟩ rfl).1
    exact ⟨⟨_, B, _, n⟩, by simp, l, (h _ rfl).2⟩
  obtain ⟨H, h, split⟩ := exists_nhds_one_split4 ((eventually_fixes (Abelian.embeddingQbar place)).and (eventually_all.2 fun j =>
    ((GalQ.isOpen_apply (y.frame.1 0 j) _).eventually_mem (x := 1) rfl).and ((GalQ.isOpen_apply (B.1 0 j) _).eventually_mem (x := 1) rfl)))
  filter_upwards [l (((tendsto_mul_remote y.z⁻¹ 1).eventually (dense_many (lead.and <| cls.and <| (Twist.tendsto_gal.eventually_mem h).and <|
    Twist.tendsto_prime.eventually ((hecke y.g y.frame B).and s)) k (inter_mem (inter_mem v w) ((map_continuous C.W.gal).inv.tendsto' 1 1 (by simp) h)))).comap _),
    (((by fun_prop : Continuous fun z => (C.W.gal γ)⁻¹ * C.W.gal z).tendsto' γ 1 (by simp)).comp lim).eventually_mem h] with y' ⟨E, card, all⟩ near
  refine ⟨E, card, fun p i => ?_⟩
  obtain ⟨t, eq, ⟨lead, cls, frob, hecke, s⟩, m⟩ := all p i
  rw [mul_one] at m
  have fix := split (mem_of_mem_nhds h) m.2 near frob
  rw [show 1 * _ * _ * _ = t.σ by simp [C.Z.phase_apply, gal]; group] at fix
  exact ⟨t.P, s, eq, (hecke ⟨_, t.isFrob, fix.1, fun j => (fix.2 j).1⟩ ⟨_, t.isFrob, fix.1, fun j => (fix.2 j).2⟩ _ (cls _ _ (y.rel y') m.1.2).2).mono
    fun g k => by linarith [lead _ _ B m.1.1 k]⟩

theorem exists_distinct {ι : Type} [Finite ι] (T : ι → C.Test) (e : 0 < ε) (B) {S} (s : S ∈ Prime.large) : ∃ R, ∀ y : ι → C.FarPoint, (∀ j, R ≤ C.Z.pos (y j).z) →
    ∃ P : ι → Legs.Prime, (Function.Injective fun j => (P j).p) ∧
      ∀ j, P j ∈ S ∧ (P j).Serves (y j).g fun g => (T j).countAt (far O.W g B) (y j).z ≤ C.genericCount (T j) + ε := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, -, h⟩ := ((atTop_basis.comap _).comap _).eventually_iff.1 (eventually_all.2 fun j => C.exists_primes (T j) e B s (Fintype.card ι))
  refine ⟨R, fun y l => ?_⟩
  choose E card P m eq serves using fun j => @h (y j) (l j) j
  obtain ⟨p, i, k⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' E).1 fun I => I.eq_empty_or_nonempty.elim (by simp +contextual) fun ⟨j, m⟩ =>
    I.card_le_univ.trans (card j ▸ Finset.card_le_card (Finset.subset_biUnion_of_mem E m))
  exact ⟨fun j => P j _ (k j), by simpa only [eq], fun j => ⟨m .., serves ..⟩⟩

theorem exists_common' {ι : Type} [Finite ι] (T : ι → C.Test) (e : 0 < ε) (B) : ∃ R, ∀ y : ι → C.FarPoint, (∀ j, R ≤ C.Z.pos (y j).z) →
    ∃ δ : Gamma D, ∀ j, (T j).countAt (far O.W (Alg.unitOf FullAdeleRing δ.1 * (y j).g) B) (y j).z ≤ C.genericCount (T j) + ε :=
  (C.exists_distinct T e B univ_mem).imp fun _ h y l => let ⟨_, i, k⟩ := h y l; exists_of_serves i fun j => (k j).2

theorem exists_common (k : ℕ) (T : C.Test) (e : 0 < ε) (B) : ∃ R, ∀ y : Fin k → C.FarPoint, (∀ j, R ≤ C.Z.pos (y j).z) →
    ∃ δ : Gamma D, ∀ j, T.countAt (far O.W (Alg.unitOf FullAdeleRing δ.1 * (y j).g) B) (y j).z ≤ C.genericCount T + ε := C.exists_common' (fun _ => T) e B

instance : C.generic.NeBot := neBot_of_least (fun T _ => C.lt_count T) fun I ε e no => by
  obtain ⟨R, h⟩ := C.exists_common' (fun T : I => T.1) e 1
  obtain ⟨y, l, no⟩ := (((tendsto_comap.eventually_ge_atTop R).and (eventually_comap.1 no)).comap _).exists (f := C.distant)
  obtain ⟨δ, h⟩ := h (fun _ => y) fun _ => l
  exact no ⟨Alg.unitOf FullAdeleRing δ.1 * y.g, 1, y.z, by simpa [mem_pairs] using y.mem⟩ rfl fun T m => h ⟨T, m⟩

variable (x : CM.Special)

theorem genericCount_le {g} (h : det g = 1) (T) : C.genericCount T ≤ C.cmCount x g T := le_of_forall_lt_imp_le_of_dense fun _ l =>
  ge_of_tendsto (C.tendsto_cmCount x g T) ((((C.along_le _).eventually (C.lt_countAt T l)).and (C.along_pairs x h)).mono fun _ k => (k.1 _ _ k.2).le)

theorem frequently_genericAt {K : Type} [NontriviallyNormedField K] (s : Split D FullAdeleRing K) : ∃ᶠ g in C.genericAt x, ∃ a, (s.sl a).1 = g := by
  rw [frequently_iff_neBot, inf_comm]
  refine neBot_of_least (fun T a l => eventually_principal.2 fun g ⟨b, e⟩ => l.trans_le (C.genericCount_le x (by
    rw [← e, det, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.mem_ker.1 (s.sl b).2, map_one, map_one]) T)) fun I ε e => frequently_principal.2 ?_
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨S, m, strong⟩ := exists_sl_of_serves s (inv_mem_nhds_one _ (I.eventually_all.2 fun T _ => countAt_near T (s := ∅) (by simp) e))
  obtain ⟨R, h⟩ := C.exists_distinct (fun T : I => T.1) e x.frame m
  obtain ⟨y, l, pair, le⟩ := (((tendsto_comap.comp (C.along_le _)).eventually_ge_atTop R).and ((C.along_pairs x (map_one det)).and
    (I.eventually_all.2 fun T _ => C.cmCount_le x T e))).exists
  obtain ⟨P, i, k⟩ := h (fun _ => ⟨_, 1, _, pair⟩) fun _ => l
  obtain ⟨a, u, near, q⟩ := strong i k
  refine ⟨_, ⟨a, rfl⟩, fun T m => ?_⟩
  have h₁ : T.countAt (far O.W _ _) _ ≤ T.countAt (far O.W _ _) _ + _ := near T m (by simp) (x.idele y.2 * (s.sl a).1 * u) (by simp) x.frame y.1
  have h₂ := q ⟨T, m⟩
  simp only [mul_one, mul_inv_cancel_right] at h₁ h₂
  linarith [le T m _ (G.modulus (s.sl a))]

theorem genericCount_le_count {T : C.Test} {Y : Fin T.m → O.L.Sub Unit} (h : ∀ a, C.N.field (Y a) ∧ T.mark a = (legs C.N).fst (Y a)) {g}
    (r : ∀ b, 1 ≤ modulus (g * (T.label b).1)) (B) : C.genericCount T ≤ (T.config (far O.W g B)).count Y := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (T.m + 2)
  obtain ⟨S, s, o⟩ := HasLim.exists_on Y
  obtain ⟨X, x, hecke⟩ := exists_leads univ_mem
  have far := (C.lt_countAt T (sub_lt_self _ p)).and (eventually_all.2 fun a =>
    ((tends_iff tendsto_id).1 ((h a).2 ▸ Tends.fst tendsto_id (h a).1)).eventually_le_const p)
  obtain ⟨R, -, far⟩ := (atTop_basis.comap _).eventually_iff.1 far
  obtain ⟨W, w, cls⟩ := exists_class_near (C := C) baseFieldEmbedding₂ x
  obtain ⟨τ, t, ⟨le, cls, hecke, large⟩, m⟩ := ((tendsto_real_remote _).eventually (dense_twisted
    (((precedes_testConfiguration T (g := g) fun b a => Claims.neighbour a B (T.degree_pos b) (r b)).count_le (C := C) (isPoint_testConfiguration T (.inl rfl) (by simp))
      (fun a => (h a).1) s p).and <| cls.and <| (Twist.tendsto_prime.eventually (hecke g B)).and 
      ((tendsto_comap.comp Twist.tendsto_u).eventually_ge_atTop (R - Real.log (modulus g)))) w)).exists
  obtain ⟨g', eq⟩ := det_surjective (det g / primeClass (t.P.under baseFieldEmbedding₂))
  obtain ⟨B', k, δ, -, -, n, -⟩ := hecke (cls _ _ (real_mem_rel ..) m).1 g' (by simpa [eq] using mem_of_mem_nhds x)
  have h₁ := le (k, _) n (isPoint_testConfiguration T (.inl rfl) (by simp)) Y (fun a => (h a).1) o
  simp only [testConfiguration_one, dist_self, Finset.sum_const_zero, add_zero] at h₁
  replace h₁ : (T.config (CM.far O.W (k * g) (B' * glQ δ⁻¹))).count Y ≤ (T.config (CM.far O.W g B)).count Y + η := h₁
  obtain ⟨z, rel⟩ := (C.W.artin baseFieldEmbedding₂).surjective (det (k * g)⁻¹)
  obtain ⟨h₂, h₃⟩ := @far z (by
    have := SteinbergRankThree.Artin.pos_eq _ rel
    simp [pos_det, n.modulus] at this large ⊢; linarith)
  have h₄ := (Theta.Config.dist_count_le (T.config (CM.far O.W (k * g) (B' * glQ δ⁻¹))) _ _).trans (Finset.sum_le_sum fun a _ => h₃ a)
  replace h₂ := h₂ _ (B' * glQ δ⁻¹) rel
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, id, Theta.Test.countAt] at h₂ h₄
  linarith [abs_le.1 h₄]

end TrueCover
end SteinbergForms
