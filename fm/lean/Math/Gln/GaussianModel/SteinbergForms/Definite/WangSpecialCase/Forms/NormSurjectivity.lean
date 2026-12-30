import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.Averaging
import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.Bounded
noncomputable section
namespace SteinbergForms.Definite.Wang.Signs
open GaussianFoundations.Ideles Filter Topology Crossing Forms Function
open scoped MatrixGroups
variable [Datum] {N : ℕ} {a : Place F → ℂ} {W₀ V₀ W V : Subgroup (Full D)ˣ} {h k : (Full D)ˣ} {q : Place F}

theorem eq_zero_of_invariant {K : Type} [NontriviallyNormedField K] (s : Split D FullAdeleRing K) {φ : auto} (f : IsForm a φ.1) (ramanujan : ∀ᶠ v in cofinite, ‖a v‖ ≤ n)
    (inv : ∀ g : SL(n, K), shift (s.gl g.toGL) φ = φ) : φ = 0 := by
  have same (h) : (fun x : NormOneGroup D FullAdeleRing => φ.1 (x * h)) = fun _ => φ.1 h :=
    (s.directFactor.denseRange (NormOneGroup.of FullAdeleRing)).equalizer (φ.2.1.comp (continuous_subtype_val.mul_const h)) continuous_const <| funext fun ⟨γ, g⟩ => by
      have := congr(($(inv (s.slAt (G.conj h⁻¹ (s.sl g))))).1 h)
      rw [show (s.slAt (G.conj h⁻¹ (s.sl g))).toGL = s.glAt (h⁻¹ * s.gl g * h⁻¹⁻¹) from Units.ext rfl, s.conj_gl, s.glAt_gl, ← s.conj_gl] at this
      simpa [Split.directFactor, mul_assoc, f.left] using this
  refine Subtype.ext (funext fun h => by_contra fun ne => ?_)
  obtain ⟨v, prime, tr, split, small, big⟩ :=
    (frequently_prime.and_eventually ((f.mul_right h).trace.and (Fibres.eventually_splitPrime.and (ramanujan.and (Fibres.tendsto_pnorm.eventually_ge_atTop ((2 * n) ^ 2)))))).exists
  have := Fact.mk prime
  obtain ⟨P, eq, int⟩ := split _ rfl
  obtain ⟨_, le⟩ := φ.2.bounded
  obtain ⟨k, x, ne⟩ := (f.mul_right h).exists_ne (fun _ _ _ => le _) (by simpa using ne) (tr _ P eq int) small big
  exact ne (mul_assoc x.1 k h ▸ congrFun (same _) x)

section
variable {K : Type} [NormedField K] (s : Split D FullAdeleRing K) {J : Subgroup (GL (Fin n) K)} {g j : GL (Fin n) K}

def others : (Full D)ˣ →* (Full D)ˣ := .mk' (fun h => (s.gl (s.glAt h))⁻¹ * h) fun a b => by
  rw [(s.commute_gl (h := _ * a) (m := s.glAt b) (by simp)).inv_right.left_comm]; simp [mul_assoc]

theorem others_apply (h) : others s h = (s.gl (s.glAt h))⁻¹ * h := rfl
@[simp] theorem others_gl (g) : others s (s.gl g) = 1 := by simp [others_apply]
@[simp] theorem glAt_others (h) : s.glAt (others s h) = 1 := by simp [others_apply]
@[simp] theorem others_others (h) : others s (others s h) = others s h := by rw [others_apply]; simp

variable (V J) in
def graft : Subgroup (Full D)ˣ := V.comap (others s) ⊓ J.comap s.glAt

theorem mem_graft : h ∈ graft V s J ↔ others s h ∈ V ∧ s.glAt h ∈ J := .rfl

theorem graft_le : graft V s J ≤ s.gl.range ⊔ V := fun h m => mul_inv_cancel_left (s.gl (s.glAt h)) h ▸ Subgroup.mul_mem_sup ⟨_, rfl⟩ m.1

theorem reducedNorm_gl_eq_of_det_eq (e : j.det = g.det) : unitReducedNorm (s.gl j) = unitReducedNorm (s.gl g) := by
  obtain ⟨x, rfl⟩ : ∃ x : SL(n, K), g * x.toGL = j :=
    ⟨⟨_, congrArg Units.val (show (g⁻¹ * j).det = 1 by simp [e])⟩, mul_eq_of_eq_inv_mul (Units.ext rfl)⟩
  rw [map_mul, map_mul, ← s.val_sl, G.unitReducedNorm_eq_one, mul_one]

theorem gl_homothety (c) : s.gl (homothety c) ∈ (central : FullAdeleRingˣ →* (Full D)ˣ).range := by
  obtain ⟨r, e⟩ := Alg.exists_eq_algebraMap (x := (s.gl (homothety c)).1) fun d => (Commute.one_right _).add_right <| by
    rw [Commute, SemiconjBy, s.mul_single, s.single_mul]; exact congrArg _ ((Algebra.commute_algebraMap_right c.1 _).sub_right (.one_right _))
  exact ⟨((isUnit_pow_iff n_ne_zero).1 (reducedNorm_algebraMap₅ (B := D) r ▸ isUnit_reducedNorm₂.2 (e ▸ Units.isUnit _))).unit, Units.ext e.symm⟩

theorem unitAt_eq (i : s.IsAt q) : (Addr.unitAt q (Finset.notMem_empty q)).range = s.gl.range := by
  have e (h : (Full D)ˣ) : Addr.unitAt q (Finset.notMem_empty q) (h.map (Addr.fin q (Finset.notMem_empty q)).toMonoidHom) = s.gl (s.glAt h) := Units.ext <| by
    have := (Addr.single_fin (Finset.notMem_empty q) (h.1 - 1)).trans (i.idem_eq ▸ s.single_mat _).symm
    rw [map_sub, map_sub s.mat, map_one, map_one] at this; exact congrArg (1 + ·) this
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨g, rfl⟩
  · exact ⟨_, (e (Addr.unitAt q (Finset.notMem_empty q) g)).symm.trans (congrArg _ (Units.ext (Addr.fin_unitAt _ g)))⟩
  · exact ⟨_, (e (s.gl g)).trans (by simp)⟩

theorem glAt_central (z) : s.glAt (central z) = homothety (z.map s.val.toMonoidHom) := Units.ext (s.mat_algebraMap z.1)

variable [IsUltrametricDist K]

theorem glAt_level (int : s.Integral) (m : h ∈ Adelic.level D ∅ N) : s.glAt h ∈ integralGL K := ⟨int.norm_le_one m, int.norm_le_one (inv_mem m)⟩

theorem glAt_integral (i : s.IsAt q) (int : s.Integral) (l : (∀ o, ‖Alg.coords (Addr.fin q o h.1)‖ ≤ 1) ∧ ∀ o, ‖Alg.coords (Addr.fin q o h⁻¹.1)‖ ≤ 1) : s.glAt h ∈ integralGL K :=
  have low {x : Full D} (l : ∀ o, ‖Alg.coords (Addr.fin q o x)‖ ≤ 1) : s.mat x ∈ integralMat _ := fun j k => by
    rw [← (i.mat_eq_iff (x := Addr.single _ (Finset.notMem_empty q) (Addr.fin q (Finset.notMem_empty q) x))).2 (Addr.fin_single ..)]
    simpa using int.norm_mat_le (N := 1) ((Addr.single_mem_lattice (Finset.notMem_empty _)).2 (by simpa using l _)).2 j k
  ⟨low l.1, low l.2⟩

variable (V) in
structure Hyper : Prop where
  le {h : (Full D)ˣ} : h ∈ V → s.glAt h ∈ vertex K
  ge {g : GL (Fin n) K} : g ∈ vertex K → s.gl g ∈ V

variable {s} (H : Hyper V s)
include H

theorem Hyper.others_mem (m : h ∈ V) : others s h ∈ V := mul_mem (inv_mem (H.ge (H.le m))) m
theorem Hyper.mul_mem (m : h ∈ V) (i : j ∈ J) : s.gl j * others s h ∈ graft V s J := by simp [mem_graft, H.others_mem m, i]

theorem Hyper.apart {L : Type} [NormedField L] {t : Split D FullAdeleRing L} (a : s.Apart t) (J) : Hyper (graft V t J) s :=
  ⟨fun m => by simpa [others_apply, a.glAt_gl] using H.le m.1, fun m => by simpa [mem_graft, others_apply, a.symm.glAt_gl] using H.ge m⟩

end

variable (V q) in
def Good : Prop := ∀ s : Split D FullAdeleRing (q.adicCompletion F), s.IsAt q → s.Integral → Hyper V s

def above (T : Finset (Place F)) : Subgroup (Full D)ˣ := T.sup fun v => (Addr.unitAt v (Finset.notMem_empty v)).range

variable (N a W₀ V₀ W V) in
structure Stage (S T : Finset (Place F)) : Prop extends Nest W V where
  within : W ≤ above T ⊔ W₀ ∧ V ≤ above T ⊔ V₀
  finite : W₀.relIndex W ≠ 0
  factor {w} : w ∈ W → ∃ v ∈ V, v⁻¹ * w ∈ W₀
  norms {h : (Full D)ˣ} : h ∈ W₀ → ∃ w ∈ W, unitReducedNorm w = unitReducedNorm h
  levels {h : (Full D)ˣ} : h ∈ Adelic.level D ∅ N → ∃ v ∈ V ⊓ Adelic.level D ∅ N, unitReducedNorm v = unitReducedNorm h
  full : above T ≤ (V.map unitReducedNorm).comap unitReducedNorm
  good {q : Place F} : q ∉ S → q ∉ T → Good W q ∧ Good V q
  mean : ∃ (ι : Type) (_ : Fintype ι) (h : ι → _), (∀ i, h i ∈ V) ∧
    ∀ φ ∈ fixedBy V₀, ∑ i, shift (h i) φ ∈ fixedBy V ∧ (IsForm a φ.1 → ∑ i, shift (h i) φ = 0 → φ = 0)

theorem exists_generator (q : Place F) : ∃ ϖ : (q.adicCompletion F)ˣ, ‖ϖ.1‖ < 1 ∧ ∀ x : (q.adicCompletion F)ˣ, ∃ k : ℤ, ‖x.1‖ = ‖ϖ.1‖ ^ k := by
  obtain ⟨ϖ, e⟩ := q.valuedAdicCompletion_surjective F (WithZero.exp (-1))
  refine ⟨.mk0 ϖ (Valued.v.ne_zero_iff.1 (e ▸ WithZero.exp_ne_zero)), Valued.toNormedField.norm_lt_one_iff.2 (e.trans_lt (by decide)), fun x => ⟨-(Valued.v x.1).log, ?_⟩⟩
  have : Valued.v x.1 = Valued.v (ϖ ^ (-(Valued.v x.1).log)) := by rw [map_zpow₀, e, ← WithZero.exp_zsmul]; simp
  rw [← norm_zpow]
  exact (Valued.toNormedField.norm_le_iff.2 this.le).antisymm (Valued.toNormedField.norm_le_iff.2 this.ge)

theorem Stage.step {S T} (A : Stage N a W₀ V₀ W V S T) (ramanujan : ∀ᶠ v in cofinite, ‖a v‖ ≤ n) (out : q ∉ S) (new : q ∉ T) {s : Split D FullAdeleRing (q.adicCompletion F)} (i : s.IsAt q)
    (int : s.Integral) (unit : ‖(N : q.adicCompletion F)‖ = 1) (w₀ : Hyper W₀ s) (v₀ : Hyper V₀ s) : ∃ W V, Stage N a W₀ V₀ W V S (T.cons q new) := by
  obtain ⟨ϖ, small, gen⟩ := exists_generator q
  have w := (A.good out new).1 s i int
  have v := (A.good out new).2 s i int
  choose d mem det low using exists_det ϖ gen
  have norm (h) : unitReducedNorm (s.gl (d (s.glAt h)) * others s h) = unitReducedNorm h := by simp [others_apply, reducedNorm_gl_eq_of_det_eq s (det _)]
  have cons : above (T.cons q new) = s.gl.range ⊔ above T := by rw [above, Finset.sup_cons, unitAt_eq s i]; rfl
  refine ⟨graft W s (chamber ϖ), graft V s (chamber ϖ), ⟨fun _ m => ⟨A.le m.1, m.2⟩, fun x y => ?_, ?_⟩, ?_, Subgroup.relIndex_ne_zero_trans A.finite ?_, fun {h} m => ?_,
    fun m => let ⟨h, m, e⟩ := A.norms m; ⟨_, w.mul_mem m (mem _), (norm h).trans e⟩, fun m => ?_, ?_, fun {r} o m => ?_, ?_⟩
  · simp only [mem_graft, map_mul, map_inv] at x y ⊢; exact ⟨A.normal x.1 y.1, mul_mem (mul_mem (inv_mem x.2) y.2) x.2⟩
  · exact (A.level.mono fun _ => v.others_mem).and <| deeply_of <| ((s.continuous_glAt.tendsto' 1 1 (map_one _)).eventually_mem (chamber_mem_nhds ϖ)).mono fun k m _ z _ =>
      ((chamber ϖ).comap s.glAt).mul_mem (by rw [Subgroup.mem_comap, glAt_central]; exact homothety_mem ..) m
  · rw [cons, sup_assoc, sup_assoc]; exact ⟨(graft_le s).trans (sup_le_sup_left A.within.1 _), (graft_le s).trans (sup_le_sup_left A.within.2 _)⟩
  · refine mt (Subgroup.relIndex_eq_zero_of_le_left (H := (vertex _).comap s.glAt ⊓ graft W s (chamber ϖ)) fun h m => (mul_mem_cancel_left (inv_mem (w.ge m.1))).1 m.2.1) ?_
    rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_comap]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.map_le_iff_le_comap.2 inf_le_right)) (relIndex_chamber ϖ)
  · obtain ⟨k, x, y⟩ := A.factor m.1
    exact ⟨_, v.mul_mem x m.2, by simpa [mul_assoc, ← others_apply] using w₀.others_mem y⟩
  · obtain ⟨h, m, e⟩ := A.levels m
    obtain ⟨x, y⟩ := Subgroup.mem_inf.1 m
    have l := low _ (glAt_level s int y)
    exact ⟨_, ⟨v.mul_mem x (mem _), mul_mem (int.gl_mem_level l.1 (norm_det_integral l) unit) ((Adelic.level D ∅ N).mul_mem (inv_mem (int.gl_glAt_mem_level y)) y)⟩, (norm h).trans e⟩
  · rw [cons]
    exact sup_le (by rintro _ ⟨g, rfl⟩; exact ⟨s.gl (d g), by simp [mem_graft, mem], reducedNorm_gl_eq_of_det_eq s (det g)⟩)
      fun _ m => let ⟨h, m, e⟩ := A.full m; ⟨_, v.mul_mem m (mem _), (norm h).trans e⟩
  · rw [Finset.mem_cons, not_or] at m
    exact (A.good o m.2).imp (fun g t j k => (g t j k).apart (j.apart i m.1) _) fun g t j k => (g t j k).apart (j.apart i m.1) _
  obtain ⟨ι, _, h, inside, mean⟩ := A.mean
  obtain ⟨r, mem, loc⟩ := exists_mean ϖ small
  refine ⟨Fin n × ι, inferInstance, fun x => s.gl (r x.1) * others s (h x.2), fun _ => v.mul_mem (inside _) (mem _), fun φ f => ?_⟩
  have same (i) : shift (others s (h i)) φ = shift (h i) φ := by
    rw [others_apply, ← (s.commute_gl (.refl _)).inv_right.eq, shift_mul, f _ (inv_mem (v₀.ge (v.le (inside i))))]
  simp only [Fintype.sum_prod_type, shift_mul, same, ← map_sum]
  obtain ⟨fix, ne⟩ := mean φ f
  obtain ⟨inv, zero⟩ := loc (shift.comp s.gl) _ fun _ m => fix _ (v.ge m)
  refine ⟨fun k m => .trans ?_ (inv _ m.2), fun f z => ne f (eq_zero_of_invariant s (isForm_of_mem f (sum_mem fun _ _ => shift_mem _)) ramanujan (zero z))⟩
  conv_lhs => rw [← mul_inv_cancel_left (s.gl (s.glAt k)) k, ← others_apply, shift_mul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [← shift_mul, (s.commute_gl (by simp)).eq, shift_mul, fix _ m.1]; rfl)

theorem exists_stage (U : Wide) (A : Nest U.group V₀) (pos : N ≠ 0) (le : Adelic.level D ∅ N ≤ V₀) (ramanujan : ∀ᶠ v in cofinite, ‖a v‖ ≤ n) :
    ∃ S, U.P.place ∈ S ∧ primesOverEll ⊆ S ∧ ∀ T, (∀ v ∈ T, v ∉ S) → ∃ W V, Stage N a U.group V₀ W V S T := by
  have := U.finite one_ne_zero
  obtain ⟨S, bad⟩ := (eventually_cofinite.1 ((eventually_cofinite_ne U.P.place).and (primesOverEll.eventually_cofinite_notMem.and ((eventually_split D ∅).and ((eventually_norm_nat F pos).and
    (eventually_all.2 fun x : U.group ⧸ (steady 1).subgroupOf U.group => (Addr.eventually_integral x.out.1.1).and (Addr.eventually_integral x.out.1⁻¹.1))))))).exists_finset
  have fine {q} (o : q ∉ S) := not_not.1 ((bad q).not.1 o)
  have good {q} (o : q ∉ S) : Good U.group q ∧ Good V₀ q := by
    obtain ⟨-, ell, -, unit, all⟩ := fine o
    suffices ∀ s : Split D FullAdeleRing (q.adicCompletion F), s.IsAt q → s.Integral → U.group ≤ (vertex _).comap s.glAt ∧ vertex _ ≤ V₀.comap s.gl from
      ⟨fun s i j => ⟨((this s i j).1 ·), fun m => A.le ((this s i j).2 m)⟩, fun s i j => ⟨fun m => (this s i j).1 (A.le m), ((this s i j).2 ·)⟩⟩
    refine fun s i int => ⟨fun h mem => ?_, sup_le ?_ fun g m => le (int.gl_mem_level m.1 (norm_det_integral m) (by simpa using unit))⟩
    · obtain ⟨⟨u, _, z, k, m, e : _ = u.1⟩, o⟩ := QuotientGroup.mk_out_eq_mul ((steady 1).subgroupOf U.group) ⟨h, mem⟩
      have := glAt_integral s i int (all (QuotientGroup.mk ⟨h, mem⟩))
      rw [o, Subgroup.coe_mul, ← e, map_mul, map_mul] at this
      exact ((vertex _).mul_mem_cancel_right (Subgroup.mul_mem_sup ⟨_, (glAt_central s z).symm⟩ (glAt_level s int m))).1 (Subgroup.mem_sup_right this)
    · rintro _ ⟨c, rfl⟩
      obtain ⟨z, e⟩ := gl_homothety s c
      rw [Subgroup.mem_comap, ← e]
      exact central_of A.level fun v l => by rw [e, val_unitNrd, ← Addr.reducedNorm_finiteComponent, i.fin_gl _ (ne_of_mem_of_not_mem l ell)]; simp
  refine ⟨S, by_contra fun o => (fine o).1 rfl, fun _ m => by_contra fun o => (fine o).2.1 m, fun T out => ?_⟩
  induction T using Finset.cons_induction with
  | empty => exact ⟨_, _, A, ⟨le_sup_right, le_sup_right⟩, by simp, fun m => ⟨1, one_mem _, by simpa⟩, fun m => ⟨_, m, rfl⟩, fun m => ⟨_, ⟨le m, m⟩, rfl⟩, bot_le,
      fun o _ => good o, Unit, inferInstance, 1, fun _ => one_mem _, fun φ f => by simpa⟩
  | cons q T new ih =>
    rw [Finset.forall_mem_cons] at out
    obtain ⟨⟨W, V, B⟩, -, -, ⟨s, e, int⟩, unit, -⟩ := And.intro (ih out.2) (fine out.1)
    have i : s.IsAt q := fun r => congrArg norm (e r)
    exact B.step ramanujan out.1 new i int (by simpa using unit) ((good out.1).1 s i int) ((good out.1).2 s i int)

end SteinbergForms.Definite.Wang.Signs
