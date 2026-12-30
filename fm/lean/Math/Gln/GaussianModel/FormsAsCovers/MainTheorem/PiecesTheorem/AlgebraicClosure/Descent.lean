import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.OneLeg
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.MarkedStrips
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ClosedFields

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass FormsAsCovers.Powers RankTwoForms.Arithmetic.Strips Lin.Sub Filter Topology
open Grand (Arith thetaCode)
open Grand.Far (Const)
open Grand.Volume (Exact)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] {F : CoverField L} [IsCover F] {R : Set Site} {ε : ℝ}

theorem exists_mix_unit (c : R.Countable) (B : F.lin.Sub Unit) (pos : 0 < ε) : ∃ (n : ℕ) (Q : Partition F.lin (Fin n)) (Γ : _),
    Q.In (On Rᶜ) ∧ F.consts Γ ∧ dist Γ (Q.mix fun i => F.flow (3 * i) B) < ε := by
  obtain ⟨Z, N, rfl⟩ := IsCover.out (F := F)
  obtain ⟨z, at_t, -, flow⟩ := exists_flow N
  let u (i : ℕ) := z (3 * i)
  have apart : Pairwise fun m n => 2 < dist (u m) (u n) := fun m n ne => by
    have := Z.abs_pos_sub_le (u m) (u n)
    rw [at_t, at_t, ← mul_sub, abs_mul, abs_of_pos three_pos] at this
    linarith [show 1 ≤ |(m : ℝ) - n| from Nat.pairwise_one_le_dist ne]
  obtain ⟨A, a, near, _, fin⟩ := Twist.exists_finiteHeight N (N.field.incl_mem B) (half_pos pos)
  obtain ⟨A', e⟩ := (CoverField.of N).field.exists_incl a
  obtain ⟨S, cS, oA, oA', oB⟩ := Site.exists_large ((eventually_on A).and ((eventually_on A').and (eventually_on B)))
  obtain ⟨L', _, _, _, ⟨ρ⟩⟩ := CoversAreCurves.out N
  obtain ⟨n, Q, Γ, alg, on, const, d⟩ := of_square (C := ρ.curve.square) (ρ.alg a) (ρ.ext.bdl_iff.2 (N.act.one_apply a ▸ (fin 1).1)) apart
    (c.union cS) (ρ.ext.on_iff.2 (On.inr oA)) (half_pos pos)
  have := ρ.ext.neBot_copies ρ.keeps ρ.swaps
  obtain ⟨j, dΓ, h⟩ := ((ρ.ext.eventually_dom Γ).and (eventually_all.2 fun i : Fin n => ((ρ.ext.eventually_dom (Q i)).and (ρ.alg_le_above (alg i))).and
    ((ρ.ext.eventually_dom (ρ.ext (N.act (u i) A))).and (ρ.ext.eventually_fix (N.act (u i) A))))).exists
  let σ : PartialFieldEmb ⟨j.dom, j.closed, j.dom_perm⟩ L := ⟨j.emb, j.map_perm⟩
  let τ : PartialFieldEmb (into σ N.field) (CoverField.of N).lin := N.field.toLin.comp (σ.restrict fun _ _ _ x => x.1) fun _ _ _ x => x.2
  have eq {X : L'.Sub Unit} (x : into σ N.field X) : (CoverField.of N).incl (τ X) = j X := N.field.incl_toLin x.2
  have dQ : Q.In (into σ N.field).toClass := fun i => (h i).1
  have mΓ : into σ N.field Γ := ⟨dΓ, N.act.constants_le (j.neutral dΓ const)⟩
  have mA (i : Fin n) : into σ N.field (ρ.ext (N.act (u i) A)) := ⟨(h i).2.1, (congrArg (N.field ·) (h i).2.2).mpr (N.act.mem _ a)⟩
  have on' : (push τ.toPartialRankEmbedding Q dQ).In (On (R ∪ S)ᶜ) := fun i => τ.on (dQ i) (on i)
  refine ⟨n, push τ.toPartialRankEmbedding Q dQ, τ Γ, on'.subset (by simp), (CoverField.consts_iff _).2 (eq mΓ ▸ j.neutral dΓ const), ?_⟩
  change dist Γ (Q.mix fun i => ρ.curve.tr (u i) (ρ.ext A)) ≤ _ at d
  simp only [ρ.tr_ext a] at d
  rw [← τ.dist_eq mΓ (dQ.mix mA), τ.map_mix (Q' := push τ.toPartialRankEmbedding Q dQ) dQ (fun _ => rfl) mA] at d
  have same (i : Fin n) : τ (ρ.ext (N.act (u i) A)) = (CoverField.of N).flow (3 * i) A' :=
    (CoverField.of N).incl.eq_iff.1 (((eq (mA i)).trans (h i).2.2).trans (e ▸ flow _ A'))
  simp only [same] at d
  have := (push τ.toPartialRankEmbedding Q dQ).dist_mix_le (fun i => on'.off_compl (((CoverField.of N).flow (3 * i)).on (On.inr oA')))
    (fun i => on'.off_compl (((CoverField.of N).flow (3 * i)).on (On.inr oB))) fun i => (Emb.dist_eq ..).le
  have b : dist B A' = dist (N.field.incl B) A := e ▸ (N.field.incl.dist_eq B A').symm
  exact (dist_triangle ..).trans_lt ((add_le_add d this).trans_lt (by linarith [dist_comm A' B, dist_comm A (N.field.incl B)]))

theorem exists_mix (c : R.Countable) (B : F.lin.Sub ι) (pos : 0 < ε) : ∃ (n : ℕ) (Q : Partition F.lin (Fin n)) (Γ : _),
    Q.In (On Rᶜ) ∧ F.consts Γ ∧ dist Γ (Q.mix fun i => F.flow (3 * i) B) < ε := by
  cases isEmpty_or_nonempty ι
  · obtain ⟨n, Q, -, o, -⟩ := exists_mix_unit (F := F) c ⊤ pos
    exact ⟨n, Q, ⊥, o, Class.bot _, by convert pos; exact dist_eq_zero.2 (le_antisymm bot_le fun x _ => mem_bot.2 (Subsingleton.elim ..))⟩
  obtain ⟨S, cS, oB⟩ := exists_on B
  obtain ⟨Φ, p, nΦ, oΦ⟩ := (Exact.rich F.consts).ample.exists_packing ι cS
  obtain ⟨S, T, cS, cT, dis, oB, oΦ⟩ := (On.indep_compl oB oΦ).exists_countable
  have base : 0 < rk (packBase Φ) := by rw [p.rk_base]; simp
  obtain ⟨n, Q, Γ, o, const, d⟩ := exists_mix_unit (c.union (cS.union cT)) (pack Φ B) (mul_pos pos base)
  have oB' (i : Fin n) := (F.flow (3 * i)).on oB
  have e t : F.flow t (pack Φ B) = pack Φ (F.flow t B) := by obtain ⟨C, -, rfl⟩ := nΦ; simp [pack]
  simp only [e] at d
  rw [Q.mix_pack (o.off_compl (On.inr (On.inr oΦ))) fun i => o.off_compl (On.inr (On.inl (oB' i))), ← p.packs.dist_unpack, p.packs.unpack_pack] at d
  have on : On Tᶜ (Q.mix fun i => F.flow (3 * i) B) := (o.subset (by grind)).mix fun i => On.compl (oB' i) dis.symm
  obtain ⟨D, k, l⟩ := F.consts.cancel (On.indep_compl oΦ on).symm.base (Class.unpack _ nΦ const) d
  exact ⟨n, Q, D, o.subset (by grind), k, by rwa [dist_comm]⟩

namespace IsLeg

variable {k k₁ N : SubField Ω} {a : SitedFieldEmbedding F.lin Ω} (h : IsLeg k a)
include h

theorem exists_mix (c : R.Countable) {X : Ω.Sub ι} (m : (k ⊔ a.range) X) (pos : 0 < ε) : ∃ (n : ℕ) (P : Partition Ω (Fin n)) (Γ : _),
    P.In a.range.toClass ∧ P.In (On Rᶜ) ∧ k Γ ∧ dist Γ (P.mix fun i => h.flow (3 * i) X) < ε := by
  have le : a.range ≤ k.adjoin fun A : F.lin.Sub Unit => a A := a.range_le.2 fun _ _ _ =>
    Tuples.Sum.le_of_unit (F := ⊤) (F' := (k.adjoin fun A : F.lin.Sub Unit => a A).preimage a) (Exact.packings (k := F.consts)) le_top
      (F.const.range_le.2 fun _ _ C => SubField.adjoin_const (h.const C)) (fun A _ => SubField.adjoin_self (A := fun A : F.lin.Sub Unit => a A) k A) trivial
  obtain ⟨n, π, t, T, r, near⟩ := SubField.exists_expr_pi (sup_le (fun _ _ _ => SubField.adjoin_const : k ≤ _) le m) (half_pos pos)
  obtain ⟨B, eq⟩ : ∃ B, a B = .pi fun i => perm (π i) (a (t i)) := ⟨.pi fun i => perm (π i) (t i), by simp [a.map_perm]⟩
  rw [← eq] at near
  obtain ⟨S, cS, sub, oX, oB, oT⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on X).and ((eventually_on B).and (eventually_on T))))
  obtain ⟨w, Q, _, o, ⟨Γ, -, rfl⟩, d⟩ := Closed.exists_mix cS B (half_pos pos)
  let P := Q.image a.toEmb
  have oP : P.In (On Sᶜ) := o.emb a
  refine ⟨w, P, T.relImage (a (F.const Γ)), fun _ => a.range_self _, oP.subset (by simpa), Class.relImage _ r (h.const Γ), ?_⟩
  have offB (i : Fin w) := oP.off_compl (a.on ((F.flow (3 * i)).on oB))
  have r' : (k ⊔ a.range) T := SubField.sup_left r
  have b : (k ⊔ a.range) (a B) := SubField.sup_right (a.range_self B)
  have l : dist (P.mix fun i => T.relImage (a (F.flow (3 * i) B))) (P.mix fun i => h.flow (3 * i) X) ≤ ε / 2 :=
    P.dist_mix_le (fun i => Class.relImage _ (oP.off_compl oT) (offB i)) (fun i => oP.off_compl ((h.flow (3 * i)).on m oX)) fun i => by
      rw [dist_comm, ← (h.flow (3 * i)).dist_eq (Class.relImage _ r' b) m, PHom.map_relImage _ r' b, h.flow_const _ r, h.flow_leg] at near
      exact near.le
  rw [P.mix_relImage (fun _ => oP.off_compl oT) offB, P.mix_const (oP.off_compl oT), ← Q.map_mix] at l
  refine (dist_triangle ..).trans_lt ((add_le_add (dist_relImage ..) l).trans_lt ?_)
  rw [dist_self, Emb.dist_eq]; linarith [show dist (F.const Γ) _ < _ from d]

variable (h₁ : IsLeg k₁ a) (low : k ≤ k₁)
include h₁ low

theorem exists_emb : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (e : PartialFieldEmb (k₁ ⊔ a.range) (FieldUltrapower (hyperfilter ℕ) (FieldUltrapower 𝒰 Ω))),
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃c : Ω.Sub ι⦄, k₁ c → e c = udiag _ _ (udiag _ _ c)) ∧ k ⊔ a.range ≤ into e ((k.upow _).upow _) := by
  obtain ⟨I, 𝒰, _, ξ, const⟩ := exists_point F
  let σ := ((a.comp F.const).upow 𝒰).comp ξ
  obtain ⟨e, p, q, -⟩ := exists_sup a (((udiag _ _).comp (udiag 𝒰 Ω)).toPartialFieldEmb k₁) (.ulim (hyperfilter ℕ) fun i => σ.comp (F.flow (-i))) fun _ _ A X x => by
    have := rk_ultralimit_eq (X := fun i : ℕ => σ (F.flow (-i) A) ⊓ udiag 𝒰 Ω X)
      ((h₁.tendsto (j := (udiag 𝒰 Ω).toPartialFieldEmb k₁) (ξ := σ) (by simp [σ, const]) A x).comp (CoverField.tendsto_past.mono_right atBot_le_cocompact))
    simpa [SitedFieldEmbedding.ultralimit_apply] using this
  refine ⟨I, 𝒰, ‹_›, e, p, sup_le (fun _ _ X x => into_apply.2 ⟨SubField.sup_left (low x), ?_⟩)
    (a.range_le.2 fun _ _ A => into_apply.2 ⟨SubField.sup_right (a.range_self A), ?_⟩)⟩
  · rw [p (low x)]; exact SubField.subfieldUltrapower_udiag_iff.2 (SubField.subfieldUltrapower_udiag_iff.2 x)
  · rw [q, SitedFieldEmbedding.ultralimit_apply]
    refine SubField.uprod_ultralimit (.of_forall fun i => ?_)
    obtain ⟨Z, _, z, e⟩ := (SitedFieldEmbedding.range_uprod ..).le (((a.comp F.const).upow 𝒰).range_self (ξ (F.flow (-i) A)))
    exact ⟨Z, ‹_›, fun i => (z i).elim fun C c => c.2 ▸ h.const C, e⟩

variable (closed : IsClosure k k)
include closed

theorem mem_of_algebraic (cl : IsClosure (k ⊔ a.range) N) {X : Ω.Sub ι} (alg : N X) (m : (k₁ ⊔ a.range) X) : (k ⊔ a.range) X := by
  obtain ⟨I, 𝒰, _, e, const, le⟩ := h.exists_emb h₁ low
  have sub : k ⊔ a.range ≤ k₁ ⊔ a.range := sup_le_sup_right low _
  have rich := h.sup_property_of_left
  refine ((k ⊔ a.range).closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  by_contra! far
  obtain ⟨S, cS, oa⟩ := exists_on X
  obtain ⟨w, P, c, old, oP, neutral, d⟩ := h₁.exists_mix cS m (half_pos pos)
  have hP : P.In (k ⊔ a.range).toClass := fun i => SubField.sup_right (old i)
  have off (i : Fin w) := oP.off_compl ((h₁.flow (3 * i)).on m oa)
  let M := P.mix fun i => h₁.flow (3 * i) X
  have mM : (k₁ ⊔ a.range) M := (hP.mono sub).mix fun _ => h₁.flow_mem le_rfl _ m
  have aM : N M := (hP.mono cl.1.le).mix fun i => cl.1.mem_closed rich (h₁.flow (3 * i)) (cl.self rich) (rich.1.mono cl.1.le)
    (fun _ _ _ x => ⟨sub x, cl.1.le (h₁.flow_mem low _ x)⟩) m alg
  have z := cl.1.mem_closed rich e ((closed.isClosure_ultrapower h.rich _).isClosure_ultrapower (h.rich.upow _) _) ((h.rich.1.upow _).upow _) (fun _ _ _ x => le x) mM aM
  have d' := d
  rw [← e.dist_eq (SubField.sup_left neutral) mM, const neutral] at d'
  obtain ⟨Y, y, l⟩ := exists_dist_lt_of_mem_ultrapower z d'
  obtain ⟨Z, z, l⟩ := exists_dist_lt_of_mem_ultrapower y l
  have : ε ≤ dist Z M := le_dist_mix hP off (fun i Y y => by
    rw [← (h₁.flow (-(3 * i))).dist_eq (h₁.flow_mem le_rfl _ m) (sub y), h₁.flow_flow _ _ m, neg_add_cancel, h₁.flow_zero m]
    exact far _ (h₁.flow_mem low _ y)) (SubField.sup_left z)
  linarith [dist_triangle_left Z M c]

theorem closed_of_le (big : IsClosure (k₁ ⊔ a.range) (k₁ ⊔ a.range)) : IsClosure (k ⊔ a.range) (k ⊔ a.range) := by
  obtain ⟨N, le, cl⟩ := big.exists_closure_le h.sup_property_of_left (sup_le_sup_right low _)
  have l : N ≤ k ⊔ a.range := fun _ _ _ n => h.mem_of_algebraic h₁ low closed cl n (le n)
  rwa [l.antisymm cl.1.le] at cl

end IsLeg

end FormsAsCovers.Summit.Closed
