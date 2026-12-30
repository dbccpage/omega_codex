import Gln.GaussianModel.RankTwo.Arithmetic.Closure.MarkedStrips
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ClosedFields
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

noncomputable section

namespace RankTwoForms.Arithmetic.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology Strips
open GaussianFoundations.Flow (line)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {ι : Type} [Finite ι] (φ : Ext L L') {B : L.Sub ι}

theorem map_mem (m : Θ.field B) : (Θ.map φ.weak).field (φ B) :=
  (fieldOf_le (F := (Θ.map φ.weak).field.preimage φ.toFieldEmbedding)).2 ⟨fun _ _ _ n => Theta.constants_le _ (φ.neutral_iff.2 n), (Θ.map φ.weak).mem⟩ m

variable (Θ) in
def tr (u : line) : PartialFieldEmb (Θ.map φ.weak).field L' := (Θ.map φ.weak).cover.act u

theorem tr_const (u) {c : L'.Sub ι} (n : Neutral c) : tr Θ φ u c = c := Acts.const _ u n
theorem tr_mem (u) {a : L'.Sub ι} (m : (Θ.map φ.weak).field a) : (Θ.map φ.weak).field (tr Θ φ u a) := (Θ.map φ.weak).cover.act.mem u m

theorem tr_map (u) (m : Θ.field B) : tr Θ φ u (φ B) = φ (Θ.cover.act u B) :=
  fieldOf_ext ((tr Θ φ u).comp (φ.toFieldEmbedding.toPartialFieldEmb Θ.field) fun _ _ _ => map_mem φ) (φ.toFieldEmbedding.compPartialFieldEmb (Θ.cover.act u)) le_rfl le_rfl
    (fun n => (tr_const φ u (φ.neutral_iff.2 n)).trans (congrArg (φ ·) (Θ.cover.act.const u n).symm))
    (fun t => ((Θ.map φ.weak).cover.act_theta u t).trans (congrArg (φ ·) (Θ.cover.act_theta u t).symm)) m

variable [HasCopies L] (σ : PartialFieldEmb Θ.field L') (fix : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → σ X = φ X)
include fix

theorem tendsto_rk (m : Θ.field B) {c : L'.Sub ι} (n : Neutral c) :
    Tendsto (fun u => rk (σ (Θ.cover.act u B) ⊓ c)) (cocompact line) (𝓝 (rk (φ B ⊓ c))) := by
  obtain ⟨S, cS, oB, oc⟩ := Site.exists_large ((eventually_on B).and (eventually_on c))
  have mean {p : line → Prop} (h : ∃ᶠ u in cocompact line, p u) {ε : ℝ} (pos : 0 < ε) : ∃ (n : ℕ) (Q : Partition L (Fin n)) (u : ℕ → line),
      (∀ i, p (u i)) ∧ |∑ i, rk (Q i) * rk (σ (Θ.cover.act (u i) B) ⊓ c) - rk (φ B ⊓ c)| < ε := by
    obtain ⟨u, all, apart⟩ := Rules.exists_spread h
    obtain ⟨k, Q, Γ, h, o, const, d⟩ := exists_mix apart cS m (half_pos pos)
    have mem (i : Fin k) : Θ.field (Θ.cover.act (u i) B) := Θ.cover.act.mem _ m
    have test (τ : PartialFieldEmb Θ.field L') : |rk (τ Γ ⊓ c) - ∑ i, rk (Q i) * rk (τ (Θ.cover.act (u i) B) ⊓ c)| < ε / 2 := by
      have o' : (push τ.toPartialRankEmbedding Q h).In (On Sᶜ) := fun i => τ.on (h i) (o i)
      rw [← τ.dist_eq (Θ.constants_le const) (h.mix mem), τ.map_mix (Q' := push τ.toPartialRankEmbedding Q h) h (fun _ => rfl) mem] at d
      have := (abs_rk_sub_le _ _).trans_lt ((dist_inf_inf _ c _ c).trans_lt (add_lt_of_lt_of_nonpos d (dist_self c).le))
      rw [Partition.rk_mix_inf _ (fun i => o'.off_compl (τ.on (mem i) (Θ.cover.act.on _ m oB))) (o'.off_compl oc)] at this
      simpa only [push, τ.rk_eq (h _)] using this
    have e u : rk (φ (Θ.cover.act u B) ⊓ c) = rk (φ B ⊓ c) := by
      rw [← (tr Θ φ u).rk_eq (Class.inf _ (map_mem φ m) (Theta.constants_le _ n)), PHom.map_inf _ (map_mem φ m) (Theta.constants_le _ n),
        tr_map φ u m, tr_const φ u n]
    have l := test σ; have l' := test (φ.toFieldEmbedding.toPartialFieldEmb _)
    simp only [SitedFieldEmbedding.toPartialFieldEmb_apply, Ext.femb_apply_eq_ext_apply, e, Q.mean_const] at l'
    rw [fix const, abs_sub_comm] at l
    exact ⟨k, Q, u, all, (abs_sub_le ..).trans_lt ((add_lt_add l l').trans_eq (by simp))⟩
  refine tendsto_order.2 ⟨fun r l => by_contra fun h => ?_, fun r l => by_contra fun h => ?_⟩ <;>
    obtain ⟨k, Q, u, all, d⟩ := mean (not_eventually.1 h) (sub_pos.2 l)
  · linarith [Q.mean_le fun i _ => not_lt.1 (all i), (abs_lt.1 d).1]
  · linarith [Q.le_mean fun i _ => not_lt.1 (all i), (abs_lt.1 d).2]

variable {k N : SubField L'} (low : k ≤ constants L') (into : σ.range ≤ k)

omit fix in
include low in
theorem sup_le_field : k ⊔ Θ.field.image φ.toFieldEmbedding ≤ (Θ.map φ.weak).field :=
  sup_le (low.trans (Theta.constants_le _)) ((SubField.gc _ _ _).2 fun _ _ _ => map_mem φ)

include low into

theorem exists_emb : ∃ e : PartialFieldEmb (Θ.map φ.weak).field (FieldUltrapower (hyperfilter ℕ) L'),
    (∀ {ι : Type} [Finite ι] (c : L'.Sub ι), Neutral c → e c = udiag _ _ c) ∧ k ⊔ Θ.field.image φ.toFieldEmbedding ≤ Integers.into e (k.upow _) := by
  let τ (n : ℕ) : PartialFieldEmb Θ.field L' := σ.comp (Θ.cover.act (line.real n)) fun _ _ _ => Θ.cover.act.mem _
  have far : Tendsto (fun n : ℕ => line.real n) (hyperfilter ℕ) (cocompact line) := line.isometry_real.isClosedEmbedding.tendsto_cocompact.comp
    ((tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop).mono_right atTop_le_cocompact)
  have same : SameType ((udiag (hyperfilter ℕ) L').toPartialFieldEmb (constants L')) (fun t => φ (Θ.A t)) fun t => PartialFieldEmb.ulim _ τ (Θ.A t) := by
    refine .of_pi fun n p t c h => ?_
    have m a := Θ.field.perm_mem (p a) (Θ.mem (t a))
    have := rk_ultralimit_eq (X := fun n => τ n (.pi fun a => perm (p a) (Θ.A (t a))) ⊓ c) ((tendsto_rk φ σ fix (Class.pi _ m) h).comp far)
    simpa [PHom.map_pi _ m, PartialFieldEmb.map_perm _ _ (Θ.mem _), φ.map_perm] using this
  obtain ⟨e, const, gen⟩ := same.exists_emb
  have l : k ≤ Integers.into e (k.upow _) := fun _ _ c h => ⟨SubField.adjoin_const (low h), by
    change k.upow _ (e c); rw [const c (low h)]; exact SubField.subfieldUltrapower_udiag_iff.2 h⟩
  refine ⟨e, const, sup_le l ((SubField.gc _ _ _).2 (fieldOf_le.2 ⟨fun _ _ X n => l (into ⟨X, Θ.constants_le n, fix n⟩), fun t => ⟨map_mem φ (Θ.mem t), ?_⟩⟩))⟩
  change k.upow _ (e (φ (Θ.A t)))
  rw [gen]; exact SubField.uprod_ultralimit (.of_forall fun n => into (σ.range_self (Θ.cover.act.mem _ (Θ.mem t))))

variable (closed : IsClosure k k) (rich : k.Rich) (isRich_field₂ : (k ⊔ Θ.field.image φ.toFieldEmbedding).Rich)
include closed rich isRich_field₂

theorem mem_of_algebraic (cl : IsClosure (k ⊔ Θ.field.image φ.toFieldEmbedding) N) {a : L'.Sub ι} (alg : N a) (m : (Θ.map φ.weak).field a) :
    (k ⊔ Θ.field.image φ.toFieldEmbedding) a := by
  obtain ⟨e, const, le⟩ := exists_emb φ σ fix low into
  have stable u : k ⊔ Θ.field.image φ.toFieldEmbedding ≤ Integers.into (tr Θ φ u) (k ⊔ Θ.field.image φ.toFieldEmbedding) :=
    sup_le (fun _ _ c h => into_apply.2 ⟨Theta.constants_le _ (low h), by rw [tr_const φ u (low h)]; exact SubField.sup_left h⟩)
      ((SubField.gc _ _ _).2 fun _ _ B h => ⟨map_mem φ h, SubField.sup_right ⟨_, Θ.cover.act.mem u h, (tr_map φ u h).symm⟩⟩)
  refine ((k ⊔ Θ.field.image φ.toFieldEmbedding).closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  by_contra! far
  have p : 0 < ε / 6 := by positivity
  obtain ⟨n, π, t, R, r, near⟩ := SubField.exists_expr_pi (k := constants L') (A := fun t => φ (Θ.A t)) m p
  obtain ⟨B, b, eq⟩ : ∃ B, Θ.field B ∧ φ B = .pi fun i => perm (π i) (φ (Θ.A (t i))) :=
    ⟨_, Class.pi _ fun i => Θ.field.perm_mem (π i) (Θ.mem (t i)), by simp [φ.map_perm]⟩
  rw [← eq] at near
  obtain ⟨S, cS, oa, oB, oR⟩ := Site.exists_large ((eventually_on a).and ((eventually_on B).and (eventually_on R)))
  obtain ⟨u, -, apart⟩ := Rules.exists_spread (Z := line) (p := fun _ => True) (.of_forall fun _ => trivial)
  obtain ⟨w, Q, Γ, h, o, sections, d⟩ := exists_mix apart cS b p
  let P := Q.image φ.toEmb
  have oP : P.In (On Sᶜ) := o.emb φ.toFieldEmbedding
  have hP : P.In (k ⊔ Θ.field.image φ.toFieldEmbedding).toClass := fun i => SubField.sup_right ⟨_, h i, rfl⟩
  have off (i : Fin w) := oP.off_compl ((tr Θ φ (u i)).on m oa)
  let M := P.mix fun i => tr Θ φ (u i) a
  have mM : (Θ.map φ.weak).field M := (hP.mono (sup_le_field φ low)).mix fun _ => tr_mem φ _ m
  have aM : N M := (hP.mono cl.1.le).mix fun i => cl.1.mem_closed isRich_field₂ (tr Θ φ (u i)) (cl.self isRich_field₂) (isRich_field₂.1.mono cl.1.le)
    (fun _ _ _ x => ⟨(stable (u i) x).1, cl.1.le (stable _ x).2⟩) m alg
  obtain ⟨c, neutral, d⟩ : ∃ c, Neutral c ∧ dist c M < ε / 3 := by
    refine ⟨R.relImage (φ Γ), Class.relImage Neutral r (φ.neutral_iff.2 sections), ?_⟩
    have offB (i : Fin w) := oP.off_compl (φ.on_iff.2 (Θ.cover.act.on (u i) b oB))
    have r' := (Θ.map φ.weak).constants_le r
    have l : dist (P.mix fun i => R.relImage (φ (Θ.cover.act (u i) B))) M ≤ ε / 6 :=
      P.dist_mix_le (fun i => Class.relImage _ (oP.off_compl oR) (offB i)) off fun i => by
        rw [dist_comm, ← (tr Θ φ (u i)).dist_eq (Class.relImage _ r' (map_mem φ b)) m, PHom.map_relImage _ r' (map_mem φ b), tr_const φ _ r, tr_map φ _ b] at near
        exact near.le
    rw [P.mix_relImage (fun _ => oP.off_compl oR) offB, P.mix_const (oP.off_compl oR), ← Q.map_mix] at l
    refine (dist_triangle ..).trans_lt ((add_le_add (dist_relImage ..) l).trans_lt ?_)
    rw [dist_self, Emb.dist_eq]; linarith
  obtain ⟨Z, _, z, eq⟩ := cl.1.mem_closed isRich_field₂ e (closed.isClosure_ultrapower rich _) (rich.1.upow _) (fun _ _ _ x => le x) mM aM
  have d' := d
  rw [← e.dist_eq (Theta.constants_le _ neutral) mM, const c neutral, ← eq, ← ulim_const_eq_ultrapowerDiagonal] at d'
  obtain ⟨i, l⟩ := ((tendsto_dist_ultralimit _ _ _).eventually_lt_const d').exists
  have : ε ≤ dist (Z i) M := le_dist_mix hP off (fun i Y y => by
    have back : tr Θ φ (u i)⁻¹ (tr Θ φ (u i) a) = a :=
      ((Θ.map φ.weak).cover.act.apply_apply _ _ m).trans (by rw [mul_inv_cancel]; exact Acts.one_apply _ m)
    rw [← (tr Θ φ (u i)⁻¹).dist_eq (tr_mem φ _ m) (stable 1 y).1, back]; exact far _ (stable _ y).2) (SubField.sup_left (z i))
  linarith [dist_triangle_left (Z i) M c]

theorem isClosure_sup [Sheaves L] [Places L] [Large L] [Large L'] (keeps : φ.KeepsSlopes) {Ω : SubField L} (cl : IsClosure Θ.field Ω) :
    IsClosure (k ⊔ Θ.field.image φ.toFieldEmbedding) (k ⊔ Ω.image φ.toFieldEmbedding) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  obtain ⟨cl', E', act⟩ := (fieldOfIntegers.2 L Θ).2.2.2 E cl L' φ keeps
  have base := sup_le_field (Θ := Θ) φ low
  obtain ⟨N, le, h⟩ := (cl'.self (Integers.rich (constants_le_fieldOf _))).exists_closure_le isRich_field₂ (base.trans E'.le)
  obtain ⟨H, _, _, _, _, _, ⟨ρ⟩⟩ := h.1
  have sub : k ⊔ Ω.image φ.toFieldEmbedding ≤ N := sup_le (le_sup_left.trans ρ.le)
    ((h.self isRich_field₂).galois_le (cl.1.image φ.toFieldEmbedding) ((Integers.rich Θ.constants_le).image _) (le_sup_right.trans ρ.le))
  obtain ⟨f, -, onto, e⟩ := ρ.exists_onto E' (.refl N) (fun _ _ _ a => ⟨fun x => base x, mem_of_algebraic φ σ fix low into closed rich isRich_field₂ h a⟩)
    (by rwa [PartialFieldEmb.range_refl])
  suffices N ≤ k ⊔ Ω.image φ.toFieldEmbedding from this.antisymm sub ▸ h
  intro κ _ X x
  refine ρ.intermediate isRich_field₂ (sup_le_sup_left ((SubField.gc φ.toFieldEmbedding).monotone_l E.le) k) sub x (onto.forall.2 fun g same => ?_)
  rw [E.faithful g fun ι _ Y y => ?_, _root_.map_one, ρ.one_apply x]
  have m : (k ⊔ Ω.image φ.toFieldEmbedding) (φ Y) := SubField.sup_right ⟨Y, y, rfl⟩
  exact φ.eq_iff.1 ((act ι g Y y).symm.trans ((e g (sub m)).trans (same ι _ m)))

end RankTwoForms.Arithmetic.Constants
