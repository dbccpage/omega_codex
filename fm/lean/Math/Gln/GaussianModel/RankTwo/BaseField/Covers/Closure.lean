import Gln.GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers
import Gln.GaussianModel.RankTwo.BaseField.Covers.Centre

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois
variable {L : Lin} [World L]

theorem continuous_apply_emb {T ι : Type} [TopologicalSpace T] [Finite ι] {F : SubField L} {σ : T → PartialFieldEmb F L} {Y : T → L.Sub ι}
    (h : ∀ X : L.Sub ι, F X → Continuous (σ · X)) (m : ∀ t, F (Y t)) (c : Continuous Y) : Continuous fun t => σ t (Y t) :=
  continuous_iff_continuousAt.2 fun z => ((h _ (m z)).tendsto z).congr_dist (by simpa [m] using (tendsto_const_nhds (x := Y z)).dist (c.tendsto z))

variable [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L}

theorem exists_closure (O : Θ.Over) : ∃ (Ω : SubField L) (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
    (_ : T2Space G) (E : GalExt Θ.field Ω G) (act : LogLeg → PartialFieldEmb Ω L), IsClosure Θ.field Ω ∧ IsClosure O.old.field Ω ∧
      (∀ t s, act t (O.old.A s) = O.old.A (s + t.1)) ∧ (∀ {ι : Type} [Finite ι] (t) {X : L.Sub ι}, Θ.field X → act t X = Θ.tr (posn (t.1, t.2.1, 0)) X) ∧
      (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Ω X → (∀ t, Ω (act t X)) ∧ act 0 X = X ∧ (∀ s t, act t (act s X) = act (s + t) X) ∧
        Continuous (act · X) ∧ ∀ t g, act t (E g X) = E g (act t X)) ∧
      ∃ (G' : Type) (_ : Group G') (_ : TopologicalSpace G') (_ : IsTopologicalGroup G') (_ : CompactSpace G') (_ : T2Space G') (K : SubField L)
        (E' : GalExt K Ω G') (i : G →ₜ* G') (cls : G' → RayClass), O.old.field ≤ K ∧ Continuous cls ∧ cls.Surjective ∧ (∀ g, E' (i g) = E g) ∧
          (∀ g, cls g = 0 → g ∈ Set.range i) ∧ (∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, Θ.field X → E' g X = Θ.tr (0, 0, cls g) X) ∧
          ∀ {ι : Type} [Finite ι] (t g) {X : L.Sub ι}, Ω X → act t (E' g X) = E' g (act t X) := by
  obtain ⟨Ω, cl⟩ := Maass.Legs.exists_isClosure O.old
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  have le := cl.le O.N.galExt.isGaloisExt
  have a t := O.le (Θ.mem t)
  obtain ⟨β, ext, h⟩ := (facts E O.old.constants_le).flow (fun t => (O.N.act (O.Z.real t)).restrict O.N.le) fun ι _ X m =>
    ⟨fun _ => O.N.apply_mem _ m, by simp [O.N.le m], by simp [O.N.le m, O.Z.real_add], (O.N.act.continuous (O.N.le m)).comp O.Z.continuous_real⟩
  have (t : ℝ) : ∃ y, ∀ s, β t (Θ.A s) = Θ.A (s + (t, y)) := by
    obtain ⟨n, ne, pow⟩ := O.exists_pow_mem
    obtain ⟨g, e⟩ := O.N.galExt.conjugate (O.N.act (O.Z.real (t / n))) ((β (t / n)).restrict le) fun _ _ _ => ext _
    have key (k : ℕ) s : β (k * (t / n)) (Θ.A s) = O.N.act ((g * O.Z.real (t / n)) ^ k) (Θ.A s) := by
      induction k with
      | zero => simp [(h (le (a s))).2.1, a s]
      | succ k ih =>
        rw [Nat.cast_succ, add_one_mul, (h (le (a s))).2.2.1, ih]
        simpa [a s, pow_succ, mul_assoc] using e (O.N.act.mem ((g * O.Z.real (t / n)) ^ k) (a s))
    refine ⟨(O.posn ⟨_, pow (g * O.Z.real (t / n))⟩).2, fun s => ?_⟩
    convert (key n s).trans (O.act_theta ⟨_, pow _⟩ s) using 4 <;> simp [O.toLogPosition_fst, O.Z.mem_ker.1 g.2, mul_div_cancel₀, ne]
  choose y hy using this
  have add s t : y (s + t) = y s + y t := by simpa [hy, Θ.injective.eq_iff] using (h (le (a 0))).2.2.1 s t
  have cA := Θ.uniformContinuous.continuous
  have cy : Continuous y := ((cA.comp (.prodMk_right 0)).isClosedEmbedding (Θ.injective.comp (Prod.mk_right_injective 0))).continuous_iff.2 <|
    (continuous_apply_emb (σ := β) (Y := fun t => Θ.A (-t, 0)) (fun _ m => (h m).2.2.2.1) (fun _ => le (a _)) (by fun_prop)).congr (by simp [hy])
  have zero t : (y t).2 = 0 := (PreconnectedSpace.constant inferInstance cy.snd).trans (congrArg Prod.snd (show y 0 = 0 by simpa using add 0 0))
  obtain ⟨q, cq, onto, res⟩ := O.N.galExt.exists_onto E ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (fun _ _ _ _ => .rfl) fun _ _ _ ⟨_, m, e⟩ => e ▸ le m
  let S := O.part.S.comap (O.Z.ker.subtype.comp q)
  have : CompactSpace S := isCompact_iff_compactSpace.1 ((O.part.S.isClosed_of_isOpen O.part.isOpen).preimage cq.subtype_val).isCompact
  let r : S →* O.part.S := MonoidHom.subgroupComap ..
  have surj z : ∃ g, (O.posn (r g)).2 = z := by
    obtain ⟨u, e⟩ := O.position_surjective (0, z)
    obtain ⟨g, k⟩ := onto ⟨u, by simp [← O.toLogPosition_fst, e]⟩
    replace k : (q g).1 = u := congrArg Subtype.val k
    exact ⟨⟨g, (k ▸ u.2 : (q g).1 ∈ _)⟩, congrArg Prod.snd ((congrArg O.posn (Subtype.ext k)).trans e)⟩
  have cr : Continuous fun g => (O.posn (r g)).2 := (O.continuous_toLogPosition.comp ((cq.subtype_val.comp continuous_subtype_val).subtype_mk _)).snd
  obtain ⟨s, cs, mul, comm, lift⟩ := exists_central (.mk' (fun g => .ofAdd (O.posn (r g)).2.1) (by simp)) cr.fst
    (fun z => (surj (z.toAdd, 0)).imp fun _ => congrArg Prod.fst)
    (.mk' (fun x : MainLog => ((posn (LogLeg.ofMain x)).2 - y x.1).1) fun u w => by
      rw [← Prod.fst_add, map_add, map_add, Prod.snd_add, Prod.fst_add u, add, add_sub_add_comm])
    ((continuous_toLogPosition.comp LogLeg.continuous_ofMain).snd.sub cy.fst').fst
  have one : s 0 = 1 := by simpa using mul 0 0
  obtain ⟨H, _, E', same, all⟩ := exists_subgroup E O.old.constants_le O.auxiliary_comparison (O.le.trans le)
  have fix (g : H) t : O.N.act (q g) (Θ.A t) = Θ.A t := (res g (a t)).symm.trans (same g ▸ E'.fixes g (Θ.mem t))
  let act (x : LogLeg) := (β x.1).comp (E (s (LogLeg.main x))) fun _ _ _ => E.mem _
  have base {ι : Type} [Finite ι] x {X : L.Sub ι} (m : O.old.field X) : act x X = O.N.act (O.Z.real x.1) X := by simp [act, E.fixes _ m, ext _ m]
  have swap {ι : Type} [Finite ι] x (g : S) {X : L.Sub ι} (m : Ω X) : act x (E g X) = E g (act x X) := by
    have := congrArg Subtype.val (comm (LogLeg.main x) g)
    simp only [Subgroup.coe_mul] at this
    simp only [act, PartialFieldEmb.comp_apply, ← (h (E.mem (s _) m)).2.2.2.2, ← E.mul_apply _ _ m, this]
  refine ⟨Ω, H, _, _, inferInstance, ‹_›, inferInstance, E', act, O.isClosure cl, cl, by simp [base, O.N.act_theta],
    fun x _ => fieldOf_ext _ _ (O.le.trans le) le_rfl (fun n => by simp [base x (O.old.constants_le n), n, Θ.cover.act.const _ n]) fun t => ?_,
    fun m => ⟨fun _ => (h (E.mem _ m)).1 _, ?_, fun x z => ?_, ?_, fun x g => same g ▸ swap x ⟨g, O.mem_of_fix (fix g)⟩ m⟩, ?_⟩
  · refine ((congrArg (β x.1 ·) ((res _ (a t)).trans (O.act_theta (r (s _)) t))).trans (hy ..)).trans (.trans ?_ (Θ.cover.act_theta _ t).symm)
    rw [add_assoc]
    refine congrArg (fun z => Θ.A (t + z)) (Prod.ext (add_eq_right.2 ((O.toLogPosition_fst _).trans (q _).2)) (Prod.ext (eq_sub_iff_add_eq.1 (lift _)) ?_))
    have : (O.posn (r (s (LogLeg.main x)))).2.2 = (O.posn (r (s 0))).2.2 := PreconnectedSpace.constant inferInstance (cr.comp cs).snd
    rw [one, r.map_one, O.toLogPosition_map_one] at this
    exact (congrArg₂ (· + ·) this (zero x.1)).trans ((add_zero _).trans rayClass.map_zero.symm)
  · simp [act, one, -LogLeg.main_apply, E.one_apply m, (h m).2.1]
  · simp [act, mul, -LogLeg.main_apply, E.mul_apply _ _ m, (h (E.mem _ (E.mem _ m))).2.2.1, (h (E.mem _ m)).2.2.2.2]
  · exact continuous_apply_emb (σ := fun x : LogLeg => β x.1) (fun _ m => (h m).2.2.2.1.fst') (fun _ => E.mem _ m) ((E.continuous m).comp (cs.comp LogLeg.continuous_main).subtype_val)
  let T : Subgroup S := ⟨⟨⟨{g | (O.posn (r g)).2.1 = 0}, by simp +contextual⟩, by simp⟩, by simp⟩
  let U := T.map S.subtype
  have : CompactSpace U := isCompact_iff_compactSpace.1 ((isClosed_eq cr.fst continuous_const).isCompact.image continuous_subtype_val)
  let j : U →* S := Subgroup.inclusion (Subgroup.map_subtype_le T)
  have tr {ι : Type} [Finite ι] (g : U) {X : L.Sub ι} (m : Θ.field X) : E g X = Θ.tr (0, 0, (O.posn (r (j g))).2.2) X := by
    obtain ⟨_, g, k, rfl⟩ := g
    exact ((res g (O.le m)).trans (O.act_eq (r g) m)).trans (congrArg (Θ.tr · X) (Prod.ext ((O.toLogPosition_fst _).trans (q _).2) (Prod.ext k rfl)))
  have sub : H ≤ U := fun g m => ⟨⟨g, O.mem_of_fix (fix ⟨g, m⟩)⟩,
    congrArg (fun z : Posn => z.2.1) (add_eq_left.1 (Θ.injective ((O.act_theta ⟨_, O.mem_of_fix (fix ⟨g, m⟩)⟩ 0).symm.trans (fix ⟨g, m⟩ 0)))), rfl⟩
  exact ⟨U, _, _, inferInstance, this, inferInstance, _, subExt E U, ⟨Subgroup.inclusion sub, continuous_inclusion sub⟩, _, le_fixedBy ..,
    cr.snd.comp (continuous_inclusion (Subgroup.map_subtype_le T)),
    fun c => (surj (0, c)).elim fun g e => ⟨⟨g, g, congrArg Prod.fst e, rfl⟩, congrArg Prod.snd e⟩, fun g => (same g).symm,
    fun g (z : (O.posn (r (j g))).2.2 = 0) => ⟨⟨g, all _ fun _ _ X m => (tr g m).trans (z ▸ Θ.cover.act.one_apply m)⟩, rfl⟩, tr, fun t g _ => swap t (j g)⟩

end RankTwoForms
