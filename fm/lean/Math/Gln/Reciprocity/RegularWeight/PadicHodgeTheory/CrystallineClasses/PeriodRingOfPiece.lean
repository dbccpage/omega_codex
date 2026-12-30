import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.Thickenings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.TotalComplexes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.InverseLimits
section
open CategoryTheory Ideal PadicHodge PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori.AmaxIdempotentQuotient
variable {p : ℕ} [Fact p.Prime]
variable {B C : Pf p} (f : B ⟶ C) {ε : B.T}

def rM : B.M0 →+* C.M0 := (Pf.mP f.f).restrict _ _ (Pf.mP_mem f.f f.tI)
theorem coe_rM_eq_mP (y : B.M0) : (rM f y : C.WittAwayP) = Pf.mP f.f y := rfl
theorem mP_alg (x : WittVector p B.T) :
    Pf.mP f.f (algebraMap _ B.WittAwayP x) = algebraMap _ C.WittAwayP (WittVector.map f.f x) := IsLocalization.map_eq _ _
def aM (B : Pf p) : B.M0 →+* B.M := algebraMap B.M0 (PadicCompletionRing₂ p B.M0)
theorem mM_aM_eq_aM_rM (y : B.M0) : Pf.mM f.f f.tI (aM B y) = aM C (rM f y) :=
  compMap_of _ _ _ _ y
theorem dense (B : Pf p) (n : ℕ) (u : B.M) : ∃ y t, u - aM B y = (p : B.M) ^ n * t := by
  obtain ⟨y, t, ht⟩ := CrystallinePoincareLemma.padicCompletion_dense (p := p) (R := B.M0) n u
  exact ⟨y, t, ht⟩
theorem prime_pow_dvd_map_iff_prime_pow_dvd (B : Pf p) (n : ℕ) (y : B.M0) : (p : B.M) ^ n ∣ aM B y ↔ (p : B.M0) ^ n ∣ y := CrystallinePoincareLemma.padicCompletion_p_pow_dvd_algebraMap n y

variable (hs : Function.Surjective f.f) (hk : RingHom.ker f.f = span {1 - ε}) (he : IsIdempotentElem ε)
include hk in
theorem f_eps : f.f ε = 1 := by
  have : 1 - ε ∈ RingHom.ker f.f := by rw [hk]; exact mem_span_singleton_self _
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this; exact this.symm

include hk he in
theorem teichmuller_mul_eq_zero_of_map_eq_zero₂ (b : WittVector p B.T) (hb : WittVector.map f.f b = 0) :
    WittVector.teichmuller p ε * b = 0 := by
  have key : ∀ t : B.T, f.f t = 0 → (Ideal.Quotient.mk (span {ε})) t = 0 → t = 0 := by
    intro t h1 h2
    rw [← RingHom.mem_ker, hk, mem_span_singleton'] at h1
    obtain ⟨u, hu⟩ := h1
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton'] at h2
    obtain ⟨v, hv⟩ := h2
    linear_combination (-ε) * hu + (-(1 - ε)) * hv + (-(u + v)) * he.eq
  refine WittVector.ext fun n => ?_
  rw [WittVector.zero_coeff]
  refine key _ ?_ ?_
  · rw [← WittVector.map_coeff, map_mul, hb, mul_zero, WittVector.zero_coeff]
  · rw [← WittVector.map_coeff, map_mul, WittVector.map_teichmuller,
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _), WittVector.teichmuller_zero, zero_mul,
      WittVector.zero_coeff]

include hk he in
theorem teichmuller_mul_eq_zero_of_map_eq_zero (w : B.WittAwayP) (hw : Pf.mP f.f w = 0) :
    algebraMap _ B.WittAwayP (WittVector.teichmuller p ε) * w = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (p : WittVector p B.T)) w
  have h1 := hw
  rw [Pf.mP, IsLocalization.map_mk'] at h1
  obtain ⟨⟨m, hm⟩, h2⟩ := (IsLocalization.mk'_eq_zero_iff _ _).1 h1
  obtain ⟨k, rfl⟩ := hm
  rw [← IsLocalization.mk'_one (M := Submonoid.powers (p : WittVector p B.T)) B.WittAwayP, ← IsLocalization.mk'_mul,
    one_mul, IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨(p : WittVector p B.T) ^ k, k, rfl⟩, ?_⟩
  have h3 : WittVector.map f.f ((p : WittVector p B.T) ^ k * a) = 0 := by
    rw [map_mul, map_pow, map_natCast]; exact h2
  have := teichmuller_mul_eq_zero_of_map_eq_zero₂ f hk he _ h3
  change (p : WittVector p B.T) ^ k * (WittVector.teichmuller p ε * a) = 0
  linear_combination this

include hs hk he in
theorem m0_surj : Function.Surjective (rM f) := by
  obtain ⟨uC, huC⟩ : IsUnit (p : C.WittAwayP) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := C.WittAwayP) (p : WittVector p C.T)
  suffices h : ∀ z ∈ C.M0, ∃ y : B.M0, (rM f y : C.WittAwayP) = z by
    intro z; obtain ⟨y, hy⟩ := h z z.2; exact ⟨y, Subtype.ext hy⟩
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨x, hx, e⟩ := hz
    obtain ⟨x', rfl⟩ := WittVector.map_surjective f.f hs x
    have h0 : (WittVector.teichmuller p ε * x').coeff 0 ∈ B.tI := by
      rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      rw [WittVector.map_coeff, C.htI, mem_span_singleton'] at hx
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', rfl⟩ := hs u
      have hs' : f.f (B.s (pb p)) = C.s (pb p) := RingHom.congr_fun f.hs _
      have : x'.coeff 0 - u' * B.s (pb p) ∈ RingHom.ker f.f := by
        rw [RingHom.mem_ker, map_sub, map_mul, ← hu, hs', sub_self]
      rw [hk, mem_span_singleton'] at this
      obtain ⟨w, hw⟩ := this
      rw [B.htI, mem_span_singleton']
      exact ⟨ε * u', by linear_combination ε * hw + w * he.eq⟩
    obtain ⟨u, hu⟩ : IsUnit (p : B.WittAwayP) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := B.WittAwayP) (p : WittVector p B.T)
    have ey : (p : B.WittAwayP) * (↑u⁻¹ * algebraMap _ _ (WittVector.teichmuller p ε * x')) =
        algebraMap _ _ (WittVector.teichmuller p ε * x') := by
      rw [← mul_assoc, ← hu, u.mul_inv, one_mul]
    refine ⟨⟨_, Algebra.subset_adjoin ⟨_, h0, ey⟩⟩, ?_⟩
    rw [coe_rM_eq_mP]
    have : Pf.mP f.f ((p : B.WittAwayP) * (↑u⁻¹ * algebraMap _ _ (WittVector.teichmuller p ε * x'))) = p * z := by
      rw [ey, mP_alg, e, map_mul, WittVector.map_teichmuller, f_eps f hk, map_one, one_mul]
    rw [map_mul, map_natCast] at this
    rw [← huC] at this
    exact (Units.mul_right_inj uC).1 this
  | algebraMap r =>
    obtain ⟨r', rfl⟩ := WittVector.map_surjective f.f hs r
    exact ⟨algebraMap _ B.M0 r', mP_alg f r'⟩
  | add x y _ _ a b =>
    obtain ⟨y1, h1⟩ := a
    obtain ⟨y2, h2⟩ := b
    exact ⟨y1 + y2, by rw [map_add, Subalgebra.coe_add, h1, h2]⟩
  | mul x y _ _ a b =>
    obtain ⟨y1, h1⟩ := a
    obtain ⟨y2, h2⟩ := b
    exact ⟨y1 * y2, by rw [map_mul, Subalgebra.coe_mul, h1, h2]⟩

def TeichmullerImage (B : Pf p) (ε : B.T) (n : ℕ) : B.AmaxModPow n := B.mq n (algebraMap (WittVector p B.T) B.M (WittVector.teichmuller p ε))
theorem alg_split (x : WittVector p B.T) :
    algebraMap (WittVector p B.T) B.M x = aM B (algebraMap _ B.M0 x) := rfl

include hs hk he in
theorem periodRingQuotientMap_surjective (n : ℕ) : Function.Surjective (Pf.Mqm f n) := by
  intro x
  obtain ⟨u, rfl⟩ := C.amaxQuotientMk_surjective n x
  obtain ⟨y, t, ht⟩ := dense C n u
  obtain ⟨y', rfl⟩ := m0_surj f hs hk he y
  refine ⟨B.mq n (aM B y'), ?_⟩
  change C.mq n (Pf.mM f.f f.tI (aM B y')) = _
  rw [mM_aM_eq_aM_rM]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  refine Ideal.Quotient.eq.2 (mem_span_singleton.2 ⟨-t, ?_⟩)
  linear_combination -ht

include hs hk he in
theorem teichmullerImage_mul_eq_zero_of_mem_ker (n : ℕ) (x : B.AmaxModPow n) (hx : Pf.Mqm f n x = 0) : TeichmullerImage B ε n * x = 0 := by
  obtain ⟨u, rfl⟩ := B.amaxQuotientMk_surjective n x
  obtain ⟨y, t, ht⟩ := dense B n u
  have e1 : B.mq n u = B.mq n (aM B y) :=
    Ideal.Quotient.eq.2 (mem_span_singleton.2 ⟨t, ht⟩)
  rw [e1] at hx ⊢
  change C.mq n (Pf.mM f.f f.tI (aM B y)) = 0 at hx
  rw [mM_aM_eq_aM_rM] at hx
  have h2 : (p : C.M) ^ n ∣ aM C (rM f y) :=
    mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
  obtain ⟨z, hz⟩ := (prime_pow_dvd_map_iff_prime_pow_dvd C n _).1 h2
  obtain ⟨z', rfl⟩ := m0_surj f hs hk he z
  have h3 : Pf.mP f.f ((y : B.WittAwayP) - p ^ n * z') = 0 := by
    have : rM f (y - p ^ n * z') = 0 := by rw [map_sub, map_mul, map_pow, map_natCast, hz, sub_self]
    have := congrArg Subtype.val this
    rw [coe_rM_eq_mP] at this
    simpa using this
  have h4 := teichmuller_mul_eq_zero_of_map_eq_zero f hk he _ h3
  have h5 : algebraMap _ B.M0 (WittVector.teichmuller p ε) * y =
      p ^ n * (algebraMap _ B.M0 (WittVector.teichmuller p ε) * z') :=
    Subtype.ext (by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubringClass.coe_natCast, Subalgebra.coe_algebraMap]
      linear_combination h4)
  rw [TeichmullerImage, ← map_mul, alg_split, ← map_mul, h5, map_mul, map_pow, map_natCast]
  change Ideal.Quotient.mk _ _ = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 (dvd_mul_right _ _))
end EichlerShimuraIwahori.AmaxIdempotentQuotient
end
end
section
open CategoryTheory PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori.InjectiveEmbeddingOfFunctors
variable {C : Type 1} [Category.{0} C]

theorem nat {G H : Fab C} (φ : G ⟶ H) {c c' : C} (v : c ⟶ c') (x : G.obj c) :
    φ.app c' (G.map v x) = H.map v (φ.app c x) := NatTrans.naturality_apply φ v x
theorem functor_map_comp_apply (G : Fab C) {a b d : C} (v : a ⟶ b) (w : b ⟶ d) (x : G.obj a) :
    G.map (v ≫ w) x = G.map w (G.map v x) := by simp
theorem map1 (G : Fab C) {a : C} (x : G.obj a) : G.map (𝟙 a) x = x := by simp

def CoinducedProductFunctor (B : C → AddCommGrpCat.{1}) : Fab C where
  obj d := AddCommGrpCat.of (∀ c, (d ⟶ c) → B c)
  map u := AddCommGrpCat.ofHom
    { toFun := fun f c w => f c (u ≫ w), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_id d := by
    ext f c w; change f c (𝟙 d ≫ w) = f c w; rw [Category.id_comp]
  map_comp u v := by
    ext f c w; change f c ((u ≫ v) ≫ w) = f c (u ≫ (v ≫ w)); rw [Category.assoc]

theorem Cg_map {B : C → AddCommGrpCat.{1}} {d d' : C} (u : d ⟶ d') (f : (CoinducedProductFunctor B).obj d) (c : C) (w : d' ⟶ c) :
    ((CoinducedProductFunctor B).map u f : ∀ c, (d' ⟶ c) → B c) c w = (f : ∀ c, (d ⟶ c) → B c) c (u ≫ w) := rfl

theorem Cg_inj (B : C → AddCommGrpCat.{1}) [∀ c, Injective (B c)] : Injective (CoinducedProductFunctor B) where
  factors {X Y} g f hf := by
    have hm : ∀ c, Mono (f.app c) := (NatTrans.mono_iff_mono_app f).1 hf
    let gc : ∀ c, X.obj c ⟶ B c := fun c => AddCommGrpCat.ofHom
      { toFun := fun x => (g.app c x : ∀ c', (c ⟶ c') → B c') c (𝟙 c)
        map_zero' := by rw [map_zero]; rfl
        map_add' := fun x y => by rw [map_add]; rfl }
    let ψ : ∀ c, Y.obj c ⟶ B c := fun c => Injective.factorThru (gc c) (f.app c)
    have hψ : ∀ c x, ψ c (f.app c x) = gc c x := fun c x =>
      ConcreteCategory.congr_hom (Injective.comp_factorThru (gc c) (f.app c)) x
    refine ⟨{ app := fun d => AddCommGrpCat.ofHom
                { toFun := fun y c w => ψ c (Y.map w y)
                  map_zero' := by funext c w; simp
                  map_add' := fun x y => by funext c w; simp }
              naturality := fun d d' u => ?_ }, ?_⟩
    · ext y; funext c w; change ψ c (Y.map w (Y.map u y)) = ψ c (Y.map (u ≫ w) y); rw [functor_map_comp_apply]
    · ext d x; funext c w
      have e : ψ c (Y.map w (f.app d x)) = (g.app d x : ∀ c', (d ⟶ c') → B c') c w := by
        rw [← nat f w x, hψ]
        change (g.app c (X.map w x) : ∀ c', (c ⟶ c') → B c') c (𝟙 c) = _
        rw [nat g w x, Cg_map, Category.comp_id]
      exact e

theorem exInj (F : Fab C) : ∃ (I : Fab C) (_ : Injective I) (i : F ⟶ I), ∀ c, Function.Injective (i.app c) := by
  let B : C → AddCommGrpCat.{1} := fun c => Injective.under (F.obj c)
  let j : ∀ c, F.obj c ⟶ B c := fun c => Injective.ι (F.obj c)
  have hj : ∀ c, Function.Injective (j c) := fun c =>
    (AddCommGrpCat.mono_iff_injective _).1 (Injective.ι_mono (F.obj c))
  let i : F ⟶ CoinducedProductFunctor B :=
    { app := fun d => AddCommGrpCat.ofHom
        { toFun := fun x c w => j c (F.map w x)
          map_zero' := by funext c w; simp
          map_add' := fun x y => by funext c w; simp }
      naturality := fun d d' u => by
        ext y; funext c w; change j c (F.map w (F.map u y)) = j c (F.map (u ≫ w) y); rw [functor_map_comp_apply] }
  refine ⟨CoinducedProductFunctor B, Cg_inj B, i, fun c x y h => ?_⟩
  have e : j c (F.map (𝟙 c) x) = j c (F.map (𝟙 c) y) := congrFun (congrFun h c) (𝟙 c)
  simpa using hj c e

@[ext] structure Sub (G : Fab C) where
  car : ∀ c, AddSubgroup (G.obj c)
  map : ∀ {c c' : C} (v : c ⟶ c') (x : G.obj c), x ∈ car c → G.map v x ∈ car c'

variable {G H : Fab C}
instance : PartialOrder (Sub G) := PartialOrder.lift Sub.car fun _ _ h => Sub.ext h
theorem Sub.le_def {X Y : Sub G} : X ≤ Y ↔ ∀ c x, x ∈ X.car c → x ∈ Y.car c := Iff.rfl
def SubfunctorsDisjoint (X Y : Sub G) : Prop := ∀ c x, x ∈ X.car c → x ∈ Y.car c → x = 0
def Sub.zero (G : Fab C) : Sub G := ⟨fun _ => ⊥, fun v x h => by
  rw [AddSubgroup.mem_bot] at h ⊢; rw [h, map_zero]⟩
def Sub.ker (φ : G ⟶ H) : Sub G := ⟨fun c => (φ.app c).hom.ker, fun v x h => by
  rw [AddMonoidHom.mem_ker] at h ⊢
  change φ.app _ (G.map v x) = 0
  rw [nat]; erw [h]; rw [map_zero]⟩
theorem Sub.mem_ker {φ : G ⟶ H} {c : C} {x : G.obj c} : x ∈ (Sub.ker φ).car c ↔ φ.app c x = 0 := Iff.rfl
def Sub.rng (φ : G ⟶ H) : Sub H := ⟨fun c => (φ.app c).hom.range, fun v x h => by
  obtain ⟨y, rfl⟩ := h
  exact ⟨G.map v y, nat φ v y⟩⟩
theorem Sub.mem_rng {φ : G ⟶ H} {c : C} {x : H.obj c} : x ∈ (Sub.rng φ).car c ↔ ∃ y, φ.app c y = x := Iff.rfl
def Sub.comap (φ : G ⟶ H) (K : Sub H) : Sub G := ⟨fun c => (K.car c).comap (φ.app c).hom, fun v x h => by
  change φ.app _ (G.map v x) ∈ K.car _
  rw [nat]; exact K.map v _ h⟩
theorem Sub.mem_comap {φ : G ⟶ H} {K : Sub H} {c : C} {x : G.obj c} :
    x ∈ (Sub.comap φ K).car c ↔ φ.app c x ∈ K.car c := Iff.rfl
def Sub.qt (S : Sub G) : Fab C where
  obj c := AddCommGrpCat.of (G.obj c ⧸ S.car c)
  map v := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (G.map v).hom fun x hx => S.map v x hx)
  map_id c := by
    ext x
    change ((G.map (𝟙 c) x : G.obj c) : G.obj c ⧸ S.car c) = _
    rw [map1]; rfl
  map_comp {a b d} v w := by
    ext x
    change ((G.map (v ≫ w) x : G.obj d) : G.obj d ⧸ S.car d) = _
    rw [functor_map_comp_apply]; rfl
def Sub.pi (S : Sub G) : G ⟶ S.qt where
  app c := AddCommGrpCat.ofHom (QuotientAddGroup.mk' _)
  naturality _ _ _ := rfl
theorem Sub.pi_eq {S : Sub G} {c : C} {x : G.obj c} : S.pi.app c x = 0 ↔ x ∈ S.car c :=
  QuotientAddGroup.eq_zero_iff x
theorem Sub.pi_surj (S : Sub G) (c : C) : Function.Surjective (S.pi.app c) :=
  QuotientAddGroup.mk_surjective
def Sub.ob (S : Sub G) : Fab C where
  obj c := AddCommGrpCat.of (S.car c)
  map v := AddCommGrpCat.ofHom (((G.map v).hom.comp (S.car _).subtype).codRestrict _ fun x => S.map v _ x.2)
  map_id c := by
    ext x; exact map1 G x.1
  map_comp v w := by
    ext x; exact functor_map_comp_apply G v w x.1
def Sub.incl (S : Sub G) : S.ob ⟶ G where
  app c := AddCommGrpCat.ofHom (S.car c).subtype
  naturality _ _ _ := rfl
theorem Sub.incl_inj (S : Sub G) (c : C) : Function.Injective (S.incl.app c) := Subtype.val_injective

theorem exMax (Z Y : Sub G) (h : SubfunctorsDisjoint Z Y) : ∃ X, Z ≤ X ∧ SubfunctorsDisjoint X Y ∧ ∀ X', X ≤ X' → SubfunctorsDisjoint X' Y → X' ≤ X := by
  obtain ⟨m, hm, hx⟩ := zorn_le_nonempty₀ {X : Sub G | SubfunctorsDisjoint X Y} (fun s hs ch y hy => by
    have key : ∀ {c} {a b : G.obj c}, (∃ X ∈ s, a ∈ X.car c) → (∃ X ∈ s, b ∈ X.car c) →
        ∃ X ∈ s, a ∈ X.car c ∧ b ∈ X.car c := by
      rintro c a b ⟨X, hX, ha⟩ ⟨X', hX', hb⟩
      rcases ch.total hX hX' with e | e
      · exact ⟨X', hX', Sub.le_def.1 e c a ha, hb⟩
      · exact ⟨X, hX, ha, Sub.le_def.1 e c b hb⟩
    let U : Sub G :=
      ⟨fun c => { carrier := {x | ∃ X ∈ s, x ∈ X.car c}
                  add_mem' := fun ha hb => by
                    obtain ⟨X, hX, a, b⟩ := key ha hb
                    exact ⟨X, hX, add_mem a b⟩
                  zero_mem' := ⟨y, hy, zero_mem _⟩
                  neg_mem' := fun ⟨X, hX, a⟩ => ⟨X, hX, neg_mem a⟩ },
       fun v x ⟨X, hX, a⟩ => ⟨X, hX, X.map v x a⟩⟩
    exact ⟨U, fun c x ⟨X, hX, a⟩ b => hs hX c x a b, fun X hX c x a => ⟨X, hX, a⟩⟩) Z h
  exact ⟨m, hm, hx.1, fun X' e d => hx.2 d e⟩
end EichlerShimuraIwahori.InjectiveEmbeddingOfFunctors
end
end
section
open CategoryTheory PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori.InjectiveHullComposition
open EichlerShimuraIwahori.InjectiveEmbeddingOfFunctors
variable {C : Type 1} [Category.{0} C]

theorem abFunctor_comp_app_apply {G H K : Fab C} (a : G ⟶ H) (b : H ⟶ K) (c : C) (x : G.obj c) :
    (a ≫ b).app c x = b.app c (a.app c x) := by simp

theorem hull (F : Fab C) : ∃ (E : Fab C) (_ : Injective E) (i : F ⟶ E),
    (∀ c, Function.Injective (i.app c)) ∧ ∀ K : Sub E, SubfunctorsDisjoint K (Sub.rng i) → ∀ c x, x ∈ K.car c → x = 0 := by
  obtain ⟨I, hI, i0, h0⟩ := exInj F
  obtain ⟨M, -, hM, mM⟩ := exMax (Sub.zero I) (Sub.rng i0) (fun c x hx _ => hx)
  obtain ⟨E1, hFE, hE, mE⟩ := exMax (Sub.rng i0) M (fun c x a b => hM c x b a)
  have ess : ∀ K : Sub M.qt, SubfunctorsDisjoint K (Sub.rng (i0 ≫ M.pi)) → ∀ c x, x ∈ K.car c → x = 0 := by
    intro K hK c x hx
    obtain ⟨y, rfl⟩ := M.pi_surj c x
    have le : M ≤ Sub.comap M.pi K := fun c x hx => by
      refine Sub.mem_comap.2 ?_
      rw [Sub.pi_eq.2 hx]; exact zero_mem _
    have dj : SubfunctorsDisjoint (Sub.comap M.pi K) (Sub.rng i0) := fun c z a b => by
      obtain ⟨f, hf⟩ := Sub.mem_rng.1 b
      have := hK c (M.pi.app c z) a (Sub.mem_rng.2 ⟨f, by rw [abFunctor_comp_app_apply, hf]⟩)
      exact hM c z (Sub.pi_eq.1 this) b
    exact Sub.pi_eq.2 (Sub.le_def.1 (mM _ le dj) c y hx)
  have jm : Mono (E1.incl ≫ M.pi) := (NatTrans.mono_iff_mono_app _).2 fun c =>
    (AddCommGrpCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx => by
      rw [abFunctor_comp_app_apply] at hx
      exact Subtype.ext (hE c _ x.2 (Sub.pi_eq.1 hx)))
  have jo : Mono E1.incl := (NatTrans.mono_iff_mono_app _).2 fun c =>
    (AddCommGrpCat.mono_iff_injective _).2 (E1.incl_inj c)
  let g : M.qt ⟶ I := Injective.factorThru E1.incl (E1.incl ≫ M.pi)
  have hg0 : (E1.incl ≫ M.pi) ≫ g = E1.incl := Injective.comp_factorThru _ _
  have hg : ∀ c x, x ∈ E1.car c → g.app c (M.pi.app c x) = x := fun c x hx => by
    let z : E1.ob.obj c := ⟨x, hx⟩
    have e : ((E1.incl ≫ M.pi) ≫ g).app c z = E1.incl.app c z := by rw [hg0]
    rw [abFunctor_comp_app_apply, abFunctor_comp_app_apply] at e; exact e
  have gf : ∀ c f, g.app c ((i0 ≫ M.pi).app c f) = i0.app c f := fun c f => by
    rw [abFunctor_comp_app_apply]; exact hg c _ (Sub.le_def.1 hFE c _ (Sub.mem_rng.2 ⟨f, rfl⟩))
  have gker : ∀ c y, g.app c y = 0 → y = 0 := fun c y hy =>
    ess (Sub.ker g) (fun c x a b => by
      obtain ⟨f, rfl⟩ := Sub.mem_rng.1 b
      have h1 := Sub.mem_ker.1 a
      rw [gf] at h1
      have : f = 0 := h0 c (h1.trans (map_zero _).symm)
      rw [this, map_zero]) c y (Sub.mem_ker.2 hy)
  have hker : ∀ c y, M.pi.app c (g.app c y) = 0 → y = 0 := fun c y hy =>
    ess (Sub.ker (g ≫ M.pi)) (fun c x a b => by
      obtain ⟨f, rfl⟩ := Sub.mem_rng.1 b
      have h1 := Sub.mem_ker.1 a
      rw [abFunctor_comp_app_apply, gf, ← abFunctor_comp_app_apply] at h1
      exact h1) c y (Sub.mem_ker.2 (by rw [abFunctor_comp_app_apply]; exact hy))
  have hX : Sub.rng g ≤ E1 := mE _ (fun c x hx => Sub.mem_rng.2 ⟨M.pi.app c x, hg c x hx⟩)
    (fun c x a b => by
      obtain ⟨y, rfl⟩ := Sub.mem_rng.1 a
      have : y = 0 := hker c y (Sub.pi_eq.2 b)
      rw [this, map_zero])
  have sec : g ≫ M.pi = 𝟙 _ := by
    ext c y
    have h1 := hg c _ (Sub.le_def.1 hX c _ (Sub.mem_rng.2 ⟨y, rfl⟩))
    have h2 := gker c (M.pi.app c (g.app c y) - y) (by rw [map_sub, h1, sub_self])
    rw [abFunctor_comp_app_apply]
    simpa using sub_eq_zero.1 h2
  refine ⟨M.qt, ⟨fun {X Y} a f hf => ⟨Injective.factorThru (a ≫ g) f ≫ M.pi, ?_⟩⟩, i0 ≫ M.pi, fun c => ?_, ess⟩
  · rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, sec, Category.comp_id]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [abFunctor_comp_app_apply] at hx
    exact h0 c ((hM c _ (Sub.pi_eq.1 hx) (Sub.mem_rng.2 ⟨x, rfl⟩)).trans (map_zero _).symm)
end EichlerShimuraIwahori.InjectiveHullComposition
end
end
section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori
namespace SubQuotientFunctors
variable {C : Type 1} [Category.{0} C]
section
variable (P : Fab C) (S : ∀ c, AddSubgroup (P.obj c))
  (hS : ∀ {c c'} (a : c ⟶ c') x, x ∈ S c → P.map a x ∈ S c')
def abSubfunctor : Fab C where
  obj c := AddCommGrpCat.of (S c)
  map {c c'} a := AddCommGrpCat.ofHom (((P.map a).hom.comp (S c).subtype).codRestrict (S c') fun x => hS a _ x.2)
  map_id c := by
    ext x
    change P.map (𝟙 c) x.1 = x.1
    rw [P.map_id]; rfl
  map_comp a b := by
    ext x
    change P.map (a ≫ b) x.1 = P.map b (P.map a x.1)
    rw [P.map_comp]; rfl
def abQuotientFunctor : Fab C where
  obj c := AddCommGrpCat.of (P.obj c ⧸ S c)
  map {c c'} a := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (P.map a).hom fun x hx => hS a x hx)
  map_id c := by
    ext x
    change (QuotientAddGroup.mk (P.map (𝟙 c) x) : P.obj c ⧸ S c) = QuotientAddGroup.mk x
    rw [P.map_id]; rfl
  map_comp {c c' c''} a b := by
    ext x
    change (QuotientAddGroup.mk (P.map (a ≫ b) x) : P.obj c'' ⧸ S c'') = QuotientAddGroup.mk (P.map b (P.map a x))
    rw [P.map_comp]; rfl
def abSubfunctorInclusion : abSubfunctor P S hS ⟶ P where
  app c := AddCommGrpCat.ofHom (S c).subtype
  naturality _ _ a := by ext x; rfl
def abQuotientFunctorProj : P ⟶ abQuotientFunctor P S hS where
  app c := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (S c))
  naturality _ _ a := by ext x; rfl
theorem sub_quo : abSubfunctorInclusion P S hS ≫ abQuotientFunctorProj P S hS = 0 := by
  ext c x
  exact (QuotientAddGroup.eq_zero_iff _).2 x.2
theorem seqSh : (ShortComplex.mk _ _ (sub_quo P S hS)).ShortExact :=
  shortExact_of _ _ _ (fun c _ _ e => Subtype.ext e)
    (fun c y => QuotientAddGroup.mk_surjective y)
    (fun c y e => ⟨⟨y, (QuotientAddGroup.eq_zero_iff _).1 e⟩, rfl⟩)
def abQuotientFunctorDesc {Z : Fab C} (b : P ⟶ Z) (hb : ∀ c x, x ∈ S c → b.app c x = 0) : abQuotientFunctor P S hS ⟶ Z where
  app c := AddCommGrpCat.ofHom (QuotientAddGroup.lift _ (b.app c).hom fun x hx => hb c x hx)
  naturality _ _ a := by
    ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact NatTrans.naturality_apply b a y
theorem abQuotientFunctorProj_comp_desc {Z : Fab C} (b : P ⟶ Z) (hb : ∀ c x, x ∈ S c → b.app c x = 0) :
    abQuotientFunctorProj P S hS ≫ abQuotientFunctorDesc P S hS b hb = b := by
  ext c x; rfl
end
section
variable {P P₀ Q : Fab C} (b : P ⟶ P₀) (hb : ∀ c, Surjective (b.app c)) (u : P ⟶ Q)
  (hu : ∀ c x, b.app c x = 0 → u.app c x = 0)
def liftOfSurjectiveApp (c : C) : P₀.obj c ⟶ Q.obj c :=
  AddCommGrpCat.ofHom ((b.app c).hom.liftOfSurjective (hb c) ⟨(u.app c).hom, fun x hx => hu c x hx⟩)
theorem liftOfSurjectiveApp_app (c : C) (y : P.obj c) : liftOfSurjectiveApp b hb u hu c (b.app c y) = u.app c y :=
  (b.app c).hom.liftOfRightInverse_comp_apply _ _ ⟨(u.app c).hom, fun x hx => hu c x hx⟩ y
def liftOfObjectwiseSurjective : P₀ ⟶ Q where
  app c := liftOfSurjectiveApp b hb u hu c
  naturality c c' a := by
    ext x; obtain ⟨y, rfl⟩ := hb c x
    change liftOfSurjectiveApp b hb u hu c' (P₀.map a (b.app c y)) = Q.map a (liftOfSurjectiveApp b hb u hu c (b.app c y))
    rw [← NatTrans.naturality_apply b a y, liftOfSurjectiveApp_app, liftOfSurjectiveApp_app, NatTrans.naturality_apply u a y]
theorem b_liftOfObjectwiseSurjective : b ≫ liftOfObjectwiseSurjective b hb u hu = u := by
  ext c x; exact liftOfSurjectiveApp_app b hb u hu c x
end
section
variable {h h' : C ⥤ Type}
def freeAbelianGenerator (h : C ⥤ Type) {c : C} (y : h.obj c) : (FreeAbelianFunctor.obj h).obj c := FreeAbelianGroup.of (ULift.up y)
theorem freeAbelianFunctor_map_app_generator (τ : h ⟶ h') {c : C} (y : h.obj c) : (FreeAbelianFunctor.map τ).app c (freeAbelianGenerator h y) = freeAbelianGenerator h' (τ.app c y) := rfl
theorem freeAbelianFunctor_obj_map_generator {c c' : C} (a : c ⟶ c') (y : h.obj c) : (FreeAbelianFunctor.obj h).map a (freeAbelianGenerator h y) = freeAbelianGenerator h (h.map a y) := rfl
theorem freeAbelianFunctor_induction_on {c : C} {M : (FreeAbelianFunctor.obj h).obj c → Prop} (z : (FreeAbelianFunctor.obj h).obj c) (h0 : M 0)
    (hg : ∀ y, M (freeAbelianGenerator h y)) (hadd : ∀ x y, M x → M y → M (x + y)) (hneg : ∀ x, M x → M (-x)) : M z :=
  FreeAbelianGroup.induction_on (motive := M) z h0 (fun y => hg y.down) (fun y hy => hneg _ hy) hadd
theorem freeAbelianFunctor_hom_ext {Q : Fab C} {u v : FreeAbelianFunctor.obj h ⟶ Q} (H : ∀ c (y : h.obj c), u.app c (freeAbelianGenerator h y) = v.app c (freeAbelianGenerator h y)) :
    u = v := by
  ext c z
  refine freeAbelianFunctor_induction_on (M := fun z => u.app c z = v.app c z) z (by simp) (H c) (fun x y hx hy => ?_) (fun x hx => ?_)
  · rw [map_add, map_add, hx, hy]
  · rw [map_neg, map_neg, hx]
theorem freeAbelianFunctor_map_app_surjective (η : h' ⟶ h) {c : C} (hs : Surjective (η.app c)) : Surjective ((FreeAbelianFunctor.map η).app c) := by
  intro z
  refine freeAbelianFunctor_induction_on (M := fun z => ∃ x, (FreeAbelianFunctor.map η).app c x = z) z ⟨0, map_zero _⟩ (fun y => ?_) ?_ ?_
  · obtain ⟨y', rfl⟩ := hs y
    exact ⟨freeAbelianGenerator h' y', rfl⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨-x, map_neg _ _⟩
def difSet (η : h' ⟶ h) (c : C) : Set ((FreeAbelianFunctor.obj h').obj c) :=
  {w | ∃ y y', η.app c y = η.app c y' ∧ w = freeAbelianGenerator h' y - freeAbelianGenerator h' y'}
theorem ker_gen (η : h' ⟶ h) {c : C} (hs : Surjective (η.app c)) (z : (FreeAbelianFunctor.obj h').obj c)
    (hz : (FreeAbelianFunctor.map η).app c z = 0) : z ∈ AddSubgroup.closure (difSet η c) := by
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let r : (FreeAbelianFunctor.obj h).obj c →+ (FreeAbelianFunctor.obj h').obj c :=
    FreeAbelianGroup.lift (fun y : ULift (h.obj c) => freeAbelianGenerator h' (s y.down))
  have key : ∀ z, z - r ((FreeAbelianFunctor.map η).app c z) ∈ AddSubgroup.closure (difSet η c) := by
    intro z
    refine freeAbelianFunctor_induction_on (M := fun z => z - r ((FreeAbelianFunctor.map η).app c z) ∈ AddSubgroup.closure (difSet η c)) z ?_ ?_ ?_ ?_
    · simp
    · intro y
      refine AddSubgroup.subset_closure ⟨y, s (η.app c y), (hs' _).symm, ?_⟩
      rw [freeAbelianFunctor_map_app_generator]
      exact congrArg (freeAbelianGenerator h' y - ·) (FreeAbelianGroup.lift_apply_of _ _)
    · intro x y hx hy
      have := add_mem hx hy
      rw [map_add, map_add]
      convert this using 1
      abel
    · intro x hx
      have := neg_mem hx
      rw [map_neg, map_neg]
      convert this using 1
      abel
  simpa [hz] using key z
end
end SubQuotientFunctors
end EichlerShimuraIwahori
end
end
section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function PerfectRingCohomology
open EichlerShimuraIwahori.SubQuotientFunctors
noncomputable section
namespace EichlerShimuraIwahori
namespace NormMapPullback
variable {C : Type 1} [Category.{0} C] {h h' : C ⥤ Type} (η : h' ⟶ h) {Δ : Type} [Fintype Δ] (t : Δ → (h' ⟶ h'))
def normMap : FreeAbelianFunctor.obj h' ⟶ FreeAbelianFunctor.obj h' := ∑ g, FreeAbelianFunctor.map (t g)
theorem sum_app {P Q : Fab C} (f : Δ → (P ⟶ Q)) (s : Finset Δ) {c : C} (x : P.obj c) :
    (∑ g ∈ s, f g).app c x = ∑ g ∈ s, (f g).app c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, NatTrans.app_add, ← ih]
    rfl
theorem nrm_app {c : C} (x : (FreeAbelianFunctor.obj h').obj c) : (normMap t).app c x = ∑ g, (FreeAbelianFunctor.map (t g)).app c x :=
  sum_app _ _ x
theorem eq_zero_of_pb_quoP_eq_zero (P : Fab C) (S : ∀ c, AddSubgroup (P.obj c))
    (hS : ∀ {c c'} (a : c ⟶ c') x, x ∈ S c → P.map a x ∈ S c') {R : Type} [CommRing R]
    (F : C ⥤ ModuleCat.{0} R) (hI : ∀ q (x : FunctorExtGroup (abSubfunctor P S hS) F q), x = 0) (q : ℕ)
    (y : FunctorExtGroup (abQuotientFunctor P S hS) F q) (e : FunctorExtGroup.pb (abQuotientFunctorProj P S hS) y = 0) : y = 0 := by
  cases q with
  | zero =>
    exact FunctorExtGroup.injP₀ F (seqSh P S hS) (e.trans (map_zero _).symm)
  | succ q =>
    obtain ⟨z, hz⟩ := (FunctorExtGroup.exP₃ F (seqSh P S hS) q y).1 e
    rw [← hz, hI q z]
    exact map_zero _
def imgSub (c : C) : AddSubgroup ((FreeAbelianFunctor.obj h').obj c) :=
  ((FreeAbelianFunctor.map η).app c).hom.ker.map ((normMap t).app c).hom
theorem map_mem_imgSub {c c' : C} (a : c ⟶ c') (x : (FreeAbelianFunctor.obj h').obj c) (hx : x ∈ imgSub η t c) :
    (FreeAbelianFunctor.obj h').map a x ∈ imgSub η t c' := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨(FreeAbelianFunctor.obj h').map a z, ?_, (NatTrans.naturality_apply (normMap t) a z)⟩
  change (FreeAbelianFunctor.map η).app c' ((FreeAbelianFunctor.obj h').map a z) = 0
  rw [NatTrans.naturality_apply (FreeAbelianFunctor.map η) a z]
  rw [show (FreeAbelianFunctor.map η).app c z = 0 from hz, map_zero]
abbrev ImageSubfunctor : Fab C := abSubfunctor (FreeAbelianFunctor.obj h') (imgSub η t) (map_mem_imgSub η t)
abbrev ImageQuotientFunctor : Fab C := abQuotientFunctor (FreeAbelianFunctor.obj h') (imgSub η t) (map_mem_imgSub η t)
variable {η t}
theorem nrm_b (hη : ∀ g, t g ≫ η = η) : normMap t ≫ FreeAbelianFunctor.map η = Fintype.card Δ • FreeAbelianFunctor.map η := by
  unfold normMap
  rw [Preadditive.sum_comp]
  simp only [← Functor.map_comp, hη, Finset.sum_const, Finset.card_univ]
theorem pb_nsmul_id {P : Fab C} {R : Type} [CommRing R] {F : C ⥤ ModuleCat.{0} R} {q : ℕ} (n : ℕ) (x : FunctorExtGroup P F q) :
    FunctorExtGroup.pb (n • 𝟙 P) x = n • x := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    exact (congrArg (Ext.comp · x (zero_add q)) (Ext.mk₀_zero _ _)).trans (Ext.zero_comp _ _ _ _ _)
  | succ n ih => rw [succ_nsmul, succ_nsmul, FunctorExtGroup.functorExtGroup_pullback_add, ih, FunctorExtGroup.pullback_id₂]
theorem core (hη : ∀ g, t g ≫ η = η) (hs : ∀ c, Surjective (η.app c)) {R : Type} [CommRing R]
    (F : C ⥤ ModuleCat.{0} R) (hI : ∀ q (x : FunctorExtGroup (ImageSubfunctor η t) F q), x = 0) (q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj h) F q)
    (hx : FunctorExtGroup.pb (FreeAbelianFunctor.map η) x = 0) : Fintype.card Δ • x = 0 := by
  have hb : ∀ c, Surjective ((FreeAbelianFunctor.map η).app c) := fun c => freeAbelianFunctor_map_app_surjective η (hs c)
  have hn : ∀ c x, x ∈ imgSub η t c → (FreeAbelianFunctor.map η).app c x = 0 := by
    rintro c _ ⟨z, hz, rfl⟩
    have e := congrArg (fun f => f.app c z) (nrm_b (t := t) hη)
    have hz' : (FreeAbelianFunctor.map η).app c z = 0 := hz
    refine e.trans ?_
    simp [hz']
  let b' : ImageQuotientFunctor η t ⟶ FreeAbelianFunctor.obj h := abQuotientFunctorDesc _ _ _ (FreeAbelianFunctor.map η) hn
  have hu : ∀ c x, (FreeAbelianFunctor.map η).app c x = 0 → (normMap t ≫ abQuotientFunctorProj _ _ (map_mem_imgSub η t)).app c x = 0 := by
    intro c x hx
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨x, hx, rfl⟩
  let tr : FreeAbelianFunctor.obj h ⟶ ImageQuotientFunctor η t := liftOfObjectwiseSurjective (FreeAbelianFunctor.map η) hb _ hu
  have e1 : abQuotientFunctorProj _ _ (map_mem_imgSub η t) ≫ b' = FreeAbelianFunctor.map η := abQuotientFunctorProj_comp_desc _ _ _ _ hn
  have e2 : FreeAbelianFunctor.map η ≫ tr = normMap t ≫ abQuotientFunctorProj _ _ (map_mem_imgSub η t) := b_liftOfObjectwiseSurjective _ hb _ hu
  have e3 : tr ≫ b' = Fintype.card Δ • 𝟙 _ := by
    have : Epi (FreeAbelianFunctor.map η) := (epi_iff_app _).2 hb
    rw [← cancel_epi (FreeAbelianFunctor.map η), ← Category.assoc, e2, Category.assoc, e1, nrm_b hη]
    simp
  have e4 : FunctorExtGroup.pb (abQuotientFunctorProj _ _ (map_mem_imgSub η t)) (FunctorExtGroup.pb b' x) = 0 := by
    rw [FunctorExtGroup.pullback_pullback₂, e1, hx]
  have e5 : FunctorExtGroup.pb b' x = 0 := eq_zero_of_pb_quoP_eq_zero _ _ (map_mem_imgSub η t) F hI q _ e4
  have e6 := congrArg (FunctorExtGroup.pb tr) e5
  rw [FunctorExtGroup.pullback_pullback₂, e3, pb_nsmul_id, map_zero] at e6
  exact e6
end NormMapPullback
end EichlerShimuraIwahori
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Ideal PerfectRingCohomology PerfectRingCohomology.B Matrix
noncomputable section
namespace EichlerShimuraIwahori.ProjectionKernel
universe u v
variable {p : ℕ} [Fact p.Prime]

theorem exists_prime_pow_smul_eq_zero_of_mem_ker_tensor {L : Type u} [AddCommGroup L] [Module ℤ_[p] L] {R : Type} [CommRing R] [Algebra ℤ_[p] R] {r : ℕ}
    (κ : L →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) (hs : Function.Surjective κ)
    (hk : ∀ x, κ x = 0 → ∃ k : ℕ, (p : ℤ_[p]) ^ k • x = 0) (X : R ⊗[ℤ_[p]] L) (h : TensorCoordinateMap κ X = 0) :
    ∃ k : ℕ, (p : ℤ_[p]) ^ k • X = 0 := by
  choose s hs using fun l => hs (Pi.single l 1)
  let G : (Fin r → R) → R ⊗[ℤ_[p]] L := fun v => ∑ l, v l ⊗ₜ s l
  have G0 : G 0 = 0 := by simp [G]
  have key : ∀ X : R ⊗[ℤ_[p]] L, ∃ k : ℕ, (p : ℤ_[p]) ^ k • X = (p : ℤ_[p]) ^ k • G (TensorCoordinateMap κ X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, G0]⟩
    | tmul a x =>
      have e : κ (x - ∑ l, κ x l • s l) = 0 := by
        rw [map_sub, map_sum]
        simp only [map_smul, hs]
        rw [sub_eq_zero]
        funext m
        simp [Pi.single_apply]
      obtain ⟨k, hk⟩ := hk _ e
      refine ⟨k, ?_⟩
      have e2 : (p : ℤ_[p]) ^ k • x = (p : ℤ_[p]) ^ k • ∑ l, κ x l • s l := by
        rw [smul_sub, sub_eq_zero] at hk; exact hk
      simp only [G, Pj_tmul_eq_smul, Pi.smul_apply, smul_eq_mul]
      rw [← TensorProduct.tmul_smul, e2, TensorProduct.tmul_smul, TensorProduct.tmul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add X Y hX hY =>
      obtain ⟨k1, h1⟩ := hX
      obtain ⟨k2, h2⟩ := hY
      refine ⟨k1 + k2, ?_⟩
      have G_add : ∀ v w, G (v + w) = G v + G w := fun v w => by
        simp only [G, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      have e1 : (p : ℤ_[p]) ^ (k1 + k2) • X = (p : ℤ_[p]) ^ (k1 + k2) • G (TensorCoordinateMap κ X) := by
        rw [pow_add, mul_comm, mul_smul, h1, ← mul_smul]
      have e2 : (p : ℤ_[p]) ^ (k1 + k2) • Y = (p : ℤ_[p]) ^ (k1 + k2) • G (TensorCoordinateMap κ Y) := by
        rw [pow_add, mul_smul, h2, ← mul_smul]
      rw [map_add, G_add, smul_add, smul_add, e1, e2]
  obtain ⟨k, hk⟩ := key X
  exact ⟨k, by rw [hk, h, G0, smul_zero]⟩
end EichlerShimuraIwahori.ProjectionKernel
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Ideal PerfectRingCohomology PerfectRingCohomology.B Matrix
noncomputable section
namespace EichlerShimuraIwahori.AdicLimitElement
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {Lt : ℕ → ℕ → Type u} [∀ i n, AddCommGroup (Lt i n)] [∀ i n, Module ℤ_[p] (Lt i n)] (T : Tow p Lt) (i : ℕ)
variable [Module.Finite ℤ_[p] (T.lim i)]
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsDomain R]
variable {M : ℕ → Type v} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

set_option maxHeartbeats 800000 in
theorem exists_of_adic_complete_action (htf : ∀ y : R, (p : ℤ_[p]) • y = 0 → y = 0) (hc : IsAdicComplete (span {(p : ℤ_[p])}) R)
    (hh : ∀ z : R, (∀ n, (p : R) ^ n ∣ z) → z = 0)
    (mr : ∀ n m, m ≤ n → M n →ₗ[R] M m) (a : ∀ n, R ⊗[ℤ_[p]] Lt i n →ₗ[R] M n)
    (ha : ∀ n m (h : m ≤ n) z, mr n m h (a n z) = a m ((T.r i h).lTensor R z))
    (μ : R) (hμ : μ ≠ 0) (k : ℕ) (hk : ∀ n z, a n z = 0 → μ ^ k • z = 0) (hs : ∀ n y, ∃ z, a n z = μ ^ k • y)
    {G : Type} (σ : G → R →ₐ[ℤ_[p]] R) (act : G → ∀ n, Lt i n →ₗ[ℤ_[p]] Lt i n)
    (hr : ∀ g n m (h : m ≤ n) x, T.r i h (act g n x) = act g m (T.r i h x))
    (actM : G → ∀ n, M n →+ M n)
    (hact : ∀ g n z, actM g n (a n z) = a n (TensorProduct.map (σ g).toLinearMap (act g n) z))
    (hmact : ∀ g n (r : R) x, actM g n (r • x) = σ g r • actM g n x) (Rel : ∀ n, M n → Prop)
    (b : R) (hb : b ≠ 0) (hC : ∀ x : ∀ n, M n, (∀ n m (h : m ≤ n), mr n m h (x n) = x m) →
      ∃ (J : Type) (e : J → R) (y : J → ∀ n, M n),
        (∀ j n m (h : m ≤ n), mr n m h (y j n) = y j m) ∧ (∀ j n g, actM g n (y j n) = y j n) ∧
        (∀ j n, Rel n (y j n)) ∧ ∀ n, ∃ F : Finset J, b • x n = ∑ j ∈ F, e j • y j n) :
    ∃ (W : Fin (rk T i) → R ⊗[ℤ_[p]] T.lim i) (y : Fin (rk T i) → ∀ n, M n),
      (∀ j n, Rel n (y j n)) ∧ (∀ j n, a n ((T.pr i n).lTensor R (W j)) = μ ^ (2 * k) • y j n) ∧
      (Matrix.of fun l j => TensorCoordinateMap (κ T i) (W j) l).det ≠ 0 ∧
      ∀ g, μ ^ (2 * k) • ((ρm T i (actLim T i (act g) (hr g))).map (algebraMap ℤ_[p] R) *
        (Matrix.of fun l j => TensorCoordinateMap (κ T i) (W j) l).map (σ g)) =
        σ g μ ^ (2 * k) • Matrix.of fun l j => TensorCoordinateMap (κ T i) (W j) l := by
  classical
  set S : Set (Fin (rk T i) → R) := {v | ∃ (W : R ⊗[ℤ_[p]] T.lim i) (y : ∀ n, M n), (∀ n, Rel n (y n)) ∧
    (∀ n, a n ((T.pr i n).lTensor R W) = μ ^ (2 * k) • y n) ∧ TensorCoordinateMap (κ T i) W = v ∧
    ∀ g, μ ^ (2 * k) • ((ρm T i (actLim T i (act g) (hr g))).map (algebraMap ℤ_[p] R) *ᵥ fun l => σ g (v l)) =
      σ g μ ^ (2 * k) • v} with hSd
  have hS : ∀ (j : Fin (rk T i)) (k' : ℕ), ∃ x ∈ Submodule.span R S,
      ∀ l, (p : R) ^ k' ∣ (Pi.single j (μ ^ (3 * k) * b) : Fin (rk T i) → R) l - x l := by
    intro j k'
    obtain ⟨x, hx⟩ := κ_surj T i (Pi.single j 1)
    obtain ⟨J, e, y, hyc, hyi, hyR, hF⟩ := hC (fun n => a n (1 ⊗ₜ T.pr i n x)) fun n m h => by
      rw [ha, LinearMap.lTensor_tmul]; congr 2; exact x.2 n m h
    choose W hW using fun jj => lift T i htf hc mr a ha μ k hk hs (y jj) (hyc jj)
    have hmem : ∀ jj, TensorCoordinateMap (κ T i) (W jj) ∈ S := fun jj => ⟨W jj, y jj, hyR jj, hW jj, rfl, fun g => by
      have h1 := lift_inv T i htf hc a μ k hk (σ g) (act g) (actM g) (hact g) (hmact g)
        (actLim T i (act g) (hr g)) (proj_actLim T i (act g) (hr g)) (y jj) (fun n => hyi jj n g) (W jj) (hW jj)
      have h2 := congrArg (TensorCoordinateMap (R := R) (κ T i)) h1
      rw [tensorCoordinates_smul, tensorCoordinates_smul, tensorCoordinates_map (κ T i) _ _ _ (κ_act T i _)] at h2
      funext l
      have h3 := congrFun h2 l
      simp only [Pi.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply] at h3 ⊢
      refine mul_left_cancel₀ (pow_ne_zero k hμ) ?_
      rw [show 3 * k = k + 2 * k by ring, pow_add] at h3
      linear_combination h3⟩
    obtain ⟨F, hFn⟩ := hF k'
    have h0 := lift_span T i a μ k hk e y W hW b x k' F hFn
    obtain ⟨Y, hY⟩ := (existsUnique_tensor_lim_lift T i htf hc).1 k' _ h0
    refine ⟨∑ jj ∈ F, (μ ^ k * e jj) • TensorCoordinateMap (κ T i) (W jj),
      Submodule.sum_mem _ fun jj _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem jj)), fun l => ?_⟩
    have h4 := congrArg (fun X => TensorCoordinateMap (R := R) (κ T i) X l) hY
    simp only [map_sub, map_sum, tensorCoordinates_smul, Pj_tmul_eq_smul, hx, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_smul] at h4
    refine ⟨TensorCoordinateMap (R := R) (κ T i) Y l, ?_⟩
    rw [Algebra.smul_def, map_pow, map_natCast] at h4
    rw [← h4]
    by_cases hl : l = j
    · subst hl
      simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hl]
  obtain ⟨v, hv, h0⟩ : ∃ v : Fin (rk T i) → Fin (rk T i) → R, (∀ j, v j ∈ S) ∧ det (Matrix.of v) ≠ 0 := by
    by_contra hcn
    push Not at hcn
    refine pow_ne_zero (rk T i) (mul_ne_zero (pow_ne_zero (3 * k) hμ) hb) (hh _ fun k' => ?_)
    choose x h1 h2 using fun j => hS j k'
    have e : (Matrix.of x).map (Ideal.Quotient.mk (Ideal.span {(p : R) ^ k'})) =
        (Matrix.diagonal fun _ => μ ^ (3 * k) * b).map (Ideal.Quotient.mk _) := by
      ext j l
      refine (Ideal.Quotient.eq.2 (mem_span_singleton.2 ?_)).symm
      have := h2 j l
      rwa [Pi.single_apply, if_congr eq_comm rfl rfl] at this
    have e2 := congrArg det e
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      PhiModuleAlgebra.det_span _ hcn x h1, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at e2
    simpa using e2
  choose W y hyR hW hWv hinv using hv
  refine ⟨W, y, hyR, hW, ?_, fun g => ?_⟩
  · have : (Matrix.of fun l j => TensorCoordinateMap (κ T i) (W j) l) = (Matrix.of v)ᵀ := by
      ext l j; simp [hWv]
    rw [this, det_transpose]; exact h0
  · ext l j
    have := congrFun (hinv j g) l
    simp only [hWv] at this ⊢
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
end EichlerShimuraIwahori.AdicLimitElement
end
end
