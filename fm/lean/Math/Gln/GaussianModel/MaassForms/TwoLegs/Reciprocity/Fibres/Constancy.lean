import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Sections
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Set Rules Frozen
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Crossings (intervalSlab)

variable {L Ω Ω' : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Tensor Ω'] {Z Z' : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {c' : GaussianFoundations.Curve L Z'}
  {q : Motives.Onto Z Z'} {ι : Type} [Finite ι] {X : L.Sub ι} {O : Set Z} {ℓ : ℕ}

def ValuesIn (x : c.Valued Ω) (K : SubField Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.Alg X → K (x X)

theorem lemma_44_3 [Complete Ω] (x : c.Valued Ω) {K : SubField Ω} (rich : K.Rich) (closed : IsClosure K K)
    (const : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → K (x X)) (o : IsOpen O) (bdd : Bornology.IsBounded O) (some : O.Nonempty)
    (apart : ∀ s ∈ O, ∀ t ∈ O, s⁻¹ * t ∈ c.periods x → s = t)
    (h : ∀ h > 0, ∀ k : ℕ, mass (O.indicator fun _ => h) < k → K (x (c.K k (O.indicator fun _ => h)))) : ValuesIn x K := by
  have one {X : L.Sub Unit} (a : c.Alg X) : K (x X) := by
    wlog off : On c.σ.sitesᶜ X generalizing X
    · obtain ⟨g, o, -⟩ := exists_off c.σ.countable X X
      simpa only [x.map_perm g a, SubField.perm_iff] using this (c.alg_perm.2 a) o
    have ⟨z, mem⟩ := some
    obtain ⟨I, 𝒰, roots⟩ := exists_roots x rich const o bdd some (c.alg_tr z⁻¹ a) (c.on_tr _ off) (fun s a t b p => by rw [apart s a t b p]) h
    have gal := isGaloisExt_of_roots (udiag 𝒰 Ω) (rich.upow _).packings (fun (_ : Unit) (Y : closure ((c.tr · (c.tr z⁻¹ X)) '' O)) => x Y.1) fun _ => roots
    rw [show (K.upow 𝒰).preimage (udiag 𝒰 Ω) = K by ext; simp] at gal
    have e : K.image (.id Ω) = K := by ext; simp
    exact e.le (closed.2 _ (.id Ω) _ ((congrArg (IsGaloisExt · _) e).mpr gal) (SubField.sup_right (SubField.mem_iSup ()
      (SubField.mem_iSup (I := closure ((c.tr · (c.tr z⁻¹ X)) '' O)) ⟨X, subset_closure ⟨z, mem, by simp⟩⟩ (SubField.single_self _)))))
  intro ι _ X a
  cases isEmpty_or_nonempty ι
  · rw [show x X = ⊥ from rk_eq_zero.1 (le_antisymm ((rk_le_card _).trans (by simp)) (rk_nonneg _))]; exact Class.bot _
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨Φ, p, n, off⟩ := c.C.ample.exists_packing ι s
  have i := On.indep_compl o off; have q := x.isPacking n p
  have := Class.unpack K.toClass (const n) (one (Class.pack _ (x.le n) a))
  rw [x.map_pack n p a i, q.packs.unpack_pack] at this
  exact K.copious.of_inf_pow (x.indep a (x.le n) i).base q.base_ne_bot this

theorem exists_push (x : c.Valued Ω) {F : SubField Ω} (σ : PartialFieldEmb F Ω') (m : ValuesIn x F) :
    ∃ y : c.Valued Ω', c.periods y = c.periods x ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), y X = σ (x X) :=
  ⟨(GaussianFoundations.PPoint.ofPEmb σ.toPartialRankEmbedding le_rfl σ.map_perm).comp x (fun _ _ _ n => m (x.le n)) m,
    Subgroup.ext fun u => forall₄_congr fun _ _ _ h => σ.eq_iff (m (c.alg_tr u h)) (m h), fun _ => rfl⟩

variable (c c' q) in
structure Subcurve : Prop where
  const : c'.C = c.C
  alg_iff {ι : Type} [Finite ι] {X : L.Sub ι} : c'.Alg X ↔ c.Alg X ∧ ∀ g, q g = 1 → c.tr g X = X
  tr {ι : Type} [Finite ι] {X : L.Sub ι} (z) : c'.Alg X → c'.tr (q z) X = c.tr z X

namespace Subcurve
variable (h : Subcurve c c' q) (x : c.Valued Ω)

def restrict : c'.Valued Ω := x.restrict (fun _ _ _ => c'.alg_of_const) (h.const ▸ le_rfl) fun _ _ _ a => (h.alg_iff.1 a).1

def galExt : GalExt (field c') (field c) q.hom.ker where
  toFun g := shift c g
  mem _ _ := c.alg_tr _
  one_apply _ := c.tr_one _
  mul_apply _ _ _ _ := (c.tr_tr ..).symm
  continuous _ := (c.continuous_tr _).comp continuous_subtype_val
  faithful g e := Subtype.ext (c.injective (by simpa using show c.tr g (c.A 1) = _ from e _ _ (c.alg_code 1)))
  fixed_iff := h.alg_iff.trans (and_congr_right' ⟨fun h g => h g g.2, fun h g m => h ⟨g, m⟩⟩)

theorem mem_periods {u} : u ∈ c'.periods (h.restrict x) ↔ ∃ z ∈ c.periods x, q z = u := by
  refine ⟨fun per => ?_, fun ⟨z, m, e⟩ ι _ X a => (congrArg (x ·) (e ▸ h.tr z a)).trans (m X (h.alg_iff.1 a).1)⟩
  obtain ⟨z, rfl⟩ := q.surjective u
  have : CompactSpace q.hom.ker := isCompact_iff_compactSpace.1 (Z.isCompact_ker.of_isClosed_subset (isClosed_eq q.hom.continuous continuous_const)
    fun g (e : q.hom g = 1) => (q.pos_hom g).symm.trans (by simp [e]))
  have m {ι : Type} [Finite ι] (X : (field c).lin.Sub ι) : c.Alg _ := (field c).incl_mem X
  let p : Galois.Point (field c).lin Ω := ⟨⟨⟨fun X => x ((field c).incl X), by simp, by simp, fun l => x.le_comap (m _) (m _) ((field c).incl.le_comap l)⟩,
    fun X => by simp [x.rk_eq (m X)]⟩, fun g X => by simp [x.map_perm g (m X)]⟩
  have val {ι : Type} [Finite ι] {X : L.Sub ι} (a : field c X) : p ((field c).toLin X) = x X := congrArg (x ·) ((field c).incl_toLin a)
  obtain ⟨g, e⟩ := h.galExt.conjugate_point (field c).toLin ((field c).toLin.comp (shift c z) fun _ _ _ => c.alg_tr _) p p fun ι _ X a =>
    have b := (h.alg_iff.1 a).1
    (val (c.alg_tr z b)).trans ((h.tr z a ▸ per X a).trans (val b).symm)
  refine ⟨g.1⁻¹ * z, fun ι _ X a => ?_, by simp [show q.hom g = 1 from g.2]⟩
  have b := c.alg_tr g.1⁻¹ a
  simpa using show x (c.tr z (c.tr g.1⁻¹ X)) = x (c.tr g (c.tr g.1⁻¹ X)) from (val (c.alg_tr z b)).symm.trans ((e b).trans (val (c.alg_tr g b)))

theorem hasLength {l : ℝ} : Z'.HasLength (c'.periods (h.restrict x)) l ↔ Z.HasLength (c.periods x) l :=
  ⟨fun ⟨p, ⟨_, m, e⟩, d⟩ => ⟨p, ((h.mem_periods x).1 m).imp fun z k => ⟨k.1, by rw [← q.pos_hom, k.2, e]⟩, fun z m => q.pos_hom z ▸ d _ ((h.mem_periods x).2 ⟨z, m, rfl⟩)⟩,
    fun ⟨p, ⟨z, m, e⟩, d⟩ => ⟨p, ⟨_, (h.mem_periods x).2 ⟨z, m, rfl⟩, (q.pos_hom z).trans e⟩,
      fun _ m => ((h.mem_periods x).1 m).elim fun z k => k.2 ▸ (q.pos_hom z).symm ▸ d z k.1⟩⟩

end Subcurve

variable (c ℓ) in
def K9 : Prop := ∃ v, Z.HasLength (c.stab v) (Real.log ℓ) ∧ (∀ u ∈ c.stab v, Z.pos u = 0 → u = 1) ∧
  ∀ h > 0, ∀ k : ℕ, mass (intervalSlab Z h 0 (Real.log ℓ)) < k → ∃ C, Neutral C ∧ Places.val v C = Places.val v (c.K k (intervalSlab Z h 0 (Real.log ℓ)))

theorem length_eq (h : Subcurve c c' q) (arith : c'.Arithmetic) (x : c.Valued Ω) (prime : ℓ.Prime) {H : Subgroup Z} (two : H.index = 2) {π : Z}
    (pos : Z.pos π = 2 * Real.log ℓ) (powers : H ⊓ c.periods x ≤ .zpowers π) (some : H ⊓ c.periods x ≠ ⊥) :
    Z'.HasLength (c'.periods (h.restrict x)) (Real.log ℓ) := by
  have log : 0 < Real.log ℓ := Real.log_pos (mod_cast prime.one_lt)
  have dvd z (m : z ∈ c.periods x) : ∃ n : ℤ, Z.pos z = n * Real.log ℓ :=
    (Subgroup.mem_zpowers_iff.1 (powers ⟨H.mul_self_mem_of_index_two two z, mul_mem m m⟩)).imp fun n e => by
      have := congrArg Z.pos e
      simp [pos] at this; linarith
  obtain zero | ⟨l, len⟩ | all := length_cases (c.isClosed_periods x)
  · refine (some (eq_bot_iff.2 fun z m => ?_)).elim
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (powers m)
    simp [show n = 0 by simpa [pos, log.ne'] using zero _ m.2]
  · obtain ⟨p, hp, rfl⟩ := arith.zeros.prime _ ((h.hasLength x).2 len)
    obtain ⟨z, m, e⟩ := len.mem
    obtain ⟨n, d⟩ := dvd z m
    lift n to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left (d ▸ e ▸ len.pos.le) log)
    have : (p : ℝ) = ℓ ^ n := Real.log_injOn_pos (by simp [hp.pos]) (by simp [prime.pos]) (by simp [← e, d])
    rwa [h.hasLength, ← (Nat.prime_dvd_prime_iff_eq hp prime).1 (hp.dvd_of_dvd_pow (n := n) (dvd_of_eq (mod_cast this)))]
  · obtain ⟨z, m, e⟩ := all (Real.log ℓ / 2)
    obtain ⟨n, d⟩ := dvd z m
    have : (2 * n : ℝ) = 1 := mul_right_cancel₀ log.ne' (by linarith)
    norm_cast at this; omega

variable [Integers.Large L] (σ : PartialFieldEmb (constants L) Ω)

theorem K9.exists_point (h : K9 c ℓ) :
    ∃ y : c.Valued Ω, Z.HasLength (c.periods y) (Real.log ℓ) ∧ ValuesIn y σ.range ∧ ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → y X = σ X := by
  obtain ⟨v, len, free, ker⟩ := h
  let val : GaussianFoundations.PPoint Neutral Neutral (Places.Fib v) :=
    ⟨fun X => Places.val v X, le_rfl, by simp, fun _ _ => (Places.val v).le_comap, fun g _ _ => Places.val_perm v g _, fun f _ => Places.val_map v f⟩
  let τ : PartialFieldEmb (constants L) _ := (udiag (hyperfilter ℕ) (Places.Fib v)).compPartialFieldEmb ⟨val.const, val.map_perm⟩
  obtain ⟨x, per, e⟩ := exists_push (c.place v) ((udiag (hyperfilter ℕ) _).toPartialFieldEmb ⊤) fun _ _ _ _ => trivial
  have values : ValuesIn x τ.range := lemma_44_3 (O := Z.pos ⁻¹' Ioo 0 (Real.log ℓ)) x ((Integers.rich le_rfl).range τ) (closed_constants τ)
    (fun n => ⟨_, c.C.neutral n, (e _).symm⟩) (isOpen_Ioo.preimage Z.continuous_pos) (isBounded_pos_preimage_Ioo ..) ⟨Z.real (Real.log ℓ / 2), by simp [len.pos]⟩
    (fun s a t b p => have p : _ ∈ c.stab v := per.le p
      inv_mul_eq_one.1 (free _ p (len.short _ p (by simp [abs_lt] at a b ⊢; constructor <;> linarith))))
    fun h pos k wide => (ker h pos k wide).imp fun C k => ⟨k.1, (congrArg (udiag (hyperfilter ℕ) _ ·) k.2).trans (e (c.K _ _)).symm⟩
  obtain ⟨y, per', e'⟩ := exists_push x (σ.comp τ.symm fun _ _ _ => τ.symm_mem) values
  exact ⟨y, by rwa [per', per], fun _ _ X a => ⟨_, τ.symm_mem (values a), (e' X).symm⟩,
    fun _ _ X n => by rw [e', e]; exact congrArg (σ ·) (τ.symm_apply_apply (c.C.neutral n))⟩

theorem valuesIn [Complete Ω] (h : Subcurve c c' q) (arith : c'.Arithmetic) (k9 : K9 c' ℓ) (x : c.Valued Ω)
    (const : ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x X = σ X) (prime : ℓ.Prime) {H : Subgroup Z} (two : H.index = 2) (o : IsOpen (H : Set Z))
    (ker : ∀ g, q g = 1 → g ∈ H) {π : Z} (pos : Z.pos π = 2 * Real.log ℓ) (powers : H ⊓ c.periods x ≤ .zpowers π) (some : H ⊓ c.periods x ≠ ⊥) :
    ValuesIn x σ.range := by
  have len := length_eq h arith x prime two pos powers some
  obtain ⟨y, len', values, same⟩ := k9.exists_point σ
  obtain ⟨s, t, meet⟩ := arith.zeros.meet (h.restrict x) y (fun _ _ X n => (const X (h.const ▸ n)).trans (same X n).symm) len len'
  have below : ValuesIn (h.restrict x) σ.range := fun _ _ X a => by
    have := values (c'.alg_tr t (c'.alg_tr s⁻¹ a))
    rwa [← meet _ (c'.alg_tr _ a), c'.tr_tr, inv_mul_cancel, c'.tr_one] at this
  replace o := ((isOpen_Ioo (a := -(Real.log ℓ / 2)) (b := Real.log ℓ / 2)).preimage Z.continuous_pos).inter o
  have b := (isBounded_pos_preimage_Ioo (-(Real.log ℓ / 2)) (Real.log ℓ / 2)).subset (inter_subset_left (t := (H : Set Z)))
  refine lemma_44_3 x ((Integers.rich le_rfl).range σ) (closed_constants σ) (fun n => ⟨_, c.C.neutral n, (const _ n).symm⟩) o b ⟨1, by simp [len.pos]⟩
    (fun s ⟨a, u⟩ t ⟨b, v⟩ p => ?_) fun r pos k _ => below (h.alg_iff.2 ⟨c.alg_K _ _, fun g e => ?_⟩)
  · obtain ⟨n, e⟩ := Subgroup.mem_zpowers_iff.1 (powers ⟨H.mul_mem (H.inv_mem u) v, p⟩)
    have := ((h.hasLength x).1 len).short _ p (by simp [abs_lt] at a b ⊢; constructor <;> linarith)
    rw [← e] at this
    rw [← inv_mul_eq_one, ← e, show n = 0 by simpa [pos, len.pos.ne'] using this, zpow_zero]
  · have z : Z.pos g = 0 := (q.pos_hom g).symm.trans (by simp [e])
    rw [← c.K_shift (isProfile_indicator o.measurableSet b pos)]
    congr 1; exact funext fun _ => indicator_const_eq_indicator_const (by simp [z, H.mul_mem_cancel_right (H.inv_mem (ker g e))])

end Maass.Legs.ReciprocityClassField.Fibres
