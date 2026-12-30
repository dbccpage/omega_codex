import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.ActingRings
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.CommutingPoints
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Centre
noncomputable section
namespace SteinbergRankThree.Isogeny.TwistData₂
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {B J P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H} [Tate] {D : TwistData₂ K B J} {y : B → Character P Γ} {Φ : L.End}

variable (D L y) in
structure Commutes (Φ : L.End) : Prop where
  fine (b) : ∀ a ∈ (finePoint L.toJets (y b)).coords, Commute Φ a
  point (b f) : ∀ a ∈ (D.point L.toJets (y ·) b f).coords, Commute Φ a
  t (j : J) : Commute Φ (L.left (D.t j))

theorem commute_point {b} (h : ∀ f, Commute Φ (L.fineMul (y b) f)) (k : ∀ a : Bop K, a.On (D.sites (.inl b)) → Commute Φ (L.left a)) (f) :
    ∀ a ∈ (D.point L.toJets (y ·) b f).coords, Commute Φ a := by
  have k (a : integralOperatorsOn K (D.sites (.inl b))) {Ψ} (c : Commute Φ Ψ) := (k a a.2.1).mul_right c
  let u := D.lift b le_rfl
  have l (j) := (k (u.x 0 j) (h gaussPoint.x₀)).add_right (k (u.x 1 j) (h gaussPoint.x₁))
  have q (v : Fin 3 → _) := ((k (v 0) ((h gaussPoint.x₀).pow_right 2)).add_right (k (v 1) ((h gaussPoint.x₀).mul_right (h gaussPoint.x₁)))).add_right
    (k (v 2) ((h gaussPoint.x₁).pow_right 2))
  rw [Pt.forall_coords]; cases f; exacts [⟨h _, h _, q u.η⟩, ⟨l 0, l 1, q u.η'⟩]

theorem commute_segre (h : ∀ b f, ∀ a ∈ (D.point L.toJets (y ·) b f).coords, Commute Φ a) (j k l) : Commute Φ (D.segre L.toJets (y ·) j k l) := by
  have {E : Type} [Ring E] {Φ i : E} {Q R : Pt E} (c : Commute Φ i) (q : ∀ a ∈ Q.coords, Commute Φ a) (r : ∀ a ∈ R.coords, Commute Φ a) :
      ∀ k l, Commute Φ (Q.segre (R.turn i) k l) := by
    rw [Pt.forall_coords] at q r
    simp (maxDischargeDepth := 6) [Pt.segre, q, r, c]
  exact this ((commute_left_scalar _ D.on_i Φ).pow_right _) (h _ _) (h _ _) k l

namespace Commutes

theorem of_scalar (h : ∀ b f, Commute Φ (L.fineMul (y b) f)) (k : ∀ a : Bop K, a.On (⋃ k, D.sites k) → Commute Φ (L.left a)) : D.Commutes L y Φ :=
  ⟨fun _ => Pt.forall_coords.2 ⟨h .., h .., h ..⟩, fun b => commute_point (h b) fun a o => k a (o.mono (Set.subset_iUnion ..)),
    fun j => k _ ((D.diffuse j).on_sites.mono (Set.subset_iUnion ..))⟩

variable (h : D.Commutes L y Φ)
include h

theorem eqn (b) : Commute Φ (D.eqn L.toJets (y ·) b) := (h.fine b _ (.inr (.inr rfl))).sub_right (h.point _ _ _ (.inr (.inr rfl)))

theorem segre (j k l) : Commute Φ (D.segre L.toJets (y ·) j k l) := commute_segre h.point j k l

theorem z (j k) : Commute Φ (D.z L.toJets (y ·) j k) := (h.segre ..).add_right ((h.t j).mul_right (h.segre ..))

end Commutes

variable (D L y) in
def commutant : Subring L.End :=
  .copy (.centralizer ((⋃ b, (finePoint L.toJets (y b)).coords) ∪ ((⋃ (b) (f), (D.point L.toJets (y ·) b f).coords) ∪ .range fun j => L.left (D.t j))))
    {Φ | D.Commutes L y Φ} <| Set.ext fun Φ =>
    ⟨fun h a => by
      simp only [Set.mem_union, Set.mem_iUnion]
      rintro (⟨b, m⟩ | ⟨b, f, m⟩ | ⟨j, rfl⟩); exacts [(h.fine b a m).symm, (h.point b f a m).symm, (h.t j).symm],
    fun h => ⟨fun b a m => (h a (.inl (Set.mem_iUnion_of_mem b m))).symm, fun b f a m => (h a (.inr (.inl (Set.mem_iUnion₂.2 ⟨b, f, m⟩)))).symm,
      fun j => (h _ (.inr (.inr ⟨j, rfl⟩))).symm⟩⟩

variable (D L y) in
def scalarC : integralOperatorsOn K ∅ →+* Centre (D.commutant L y) :=
  let φ := leftOn L.toJets (Set.empty_disjoint _)
  .mk' ⟨⟨fun a => .mk (L.left a.1) (Commutes.of_scalar (fun _ _ => (commute_left_scalar _ a.2.1 _).symm) fun _ _ => (commute_left_scalar _ a.2.1 _).symm)
    fun _ _ => commute_left_scalar _ a.2.1 _, Centre.val_injective φ.map_one⟩, fun a b => Centre.val_injective (φ.map_mul a b)⟩
    fun a b => Centre.val_injective (φ.map_add a b)

def param (f : Bool) : Cl := bif f then 0 else Tate.t

variable (D) in
theorem ringHom_integralOperators_equations {A : Type} [CommRing A] (f : integralOperatorsOn K ∅ →+* A) (j) : letI i := f ⟨D.i, D.on_i, D.norm_i⟩ ^ (D.pencil j).n
    letI t := f (constOn K _ (param (D.pencil j).flavour)); i ^ 4 = 1 ∧ t * i ^ 2 = t := by
  have : f ⟨D.i, D.on_i, D.norm_i⟩ ^ 2 = -1 := by rw [← map_pow, ← f.map_one, ← map_neg]; exact congrArg f (Subtype.ext D.sq)
  rw [pow_mul _ 2 2, pow_right_comm _ (D.pencil j).n, this]
  refine ⟨by rw [pow_right_comm]; simp, ?_⟩
  cases h : (D.pencil j).flavour
  exacts [by simp [((D.pencil j).even h).neg_one_pow], by simp [param]]

variable (y) (o : ∀ k, Disjoint (D.sites k) L.allSites)
include o

theorem off_chart (k) : Disjoint (D.sites k) L.chart.sites := (o k).mono_right Set.subset_union_right

theorem commute_left_fine {k} {a : Bop K} (h : a.On (D.sites k)) (u : P → Clˣ) (f) : Commute (L.left a) (L.fineMul u f) :=
  (Jets.Off.of_on h (off_chart o k)).commute_fine ..

theorem commute_left {k l} {a b : Bop K} (p : a.On (D.sites k)) (q : b.On (D.sites l)) (n : k ≠ l) : Commute (L.left a) (L.left b) :=
  have u := Jets.Off.of_on p (off_chart o k)
  have v := Jets.Off.of_on q (off_chart o l)
  (u.left_mul v).symm.trans ((congrArg _ (p.commute q (D.apart n))).trans (v.left_mul u))

theorem commute_left_point {k b} {a : Bop K} (p : a.On (D.sites k)) (n : k ≠ .inl b) (f) :
    ∀ Φ ∈ (D.point L.toJets (y ·) b f).coords, Commute (L.left a) Φ := commute_point (commute_left_fine o p _) (fun _ q => commute_left o p q n) f

theorem commutes_fine (u : P → Clˣ) (f) : D.Commutes L y (L.fineMul u f) := .of_scalar (fun _ _ => Jets.commute_fine_fine ..) fun _ h =>
  ((Jets.Off.of_on h (Set.disjoint_iUnion_left.2 (off_chart o))).commute_fine ..).symm

theorem commute_homs (b a f) : Commute (leftOn L.toJets (off_chart o (.inl b)) a) (L.fineHom (y b).isFn f) := commute_left_fine o a.2.1 ..

theorem point_eq (b f) : D.point L.toJets (y ·) b f =
    ((D.lift b le_rfl).map (leftOn L.toJets (off_chart o (.inl b)))).point (gaussPoint.map (L.fineHom (y b).isFn)) f := rfl

theorem commutes_point (b f) : ∀ a ∈ (D.point L.toJets (y ·) b f).coords, D.Commutes L y a := fun a m => by
  have F (u g) := ((commutes_fine y o u g).point b f a m).symm
  refine ⟨fun _ => Pt.forall_coords.2 ⟨F .., F .., F ..⟩, fun c g => ?_, fun j => (commute_left_point y o (D.diffuse j).on_sites nofun f a m).symm⟩
  obtain rfl | n := eq_or_ne c b
  · rw [point_eq y o] at m ⊢; exact (D.isIsogeny_lift c _).commute_point _ (commute_homs y o c) f g a m
  · exact commute_point (F _) (fun _ p => (commute_left_point y o p (by simpa) f a m).symm) g

theorem commutes_t (j) : D.Commutes L y (L.left (D.t j)) :=
  have p := (D.diffuse j).on_sites
  have F := commute_left_fine o p
  ⟨fun _ => Pt.forall_coords.2 ⟨F .., F .., F ..⟩, fun _ => commute_left_point y o p nofun, fun k => by
    obtain rfl | n := eq_or_ne j k
    exacts [.refl _, commute_left o p (D.diffuse k).on_sites (by simpa)]⟩

def centreFinePoint (b : B) : Pt (Centre (D.commutant L y)) := Centre.point (finePoint L.toJets (y b))
  ((Pt.forall_coords (p := D.Commutes L y)).2 (by simp only [finePoint, commutes_fine y o, and_self])) fun _ h => Commutes.fine h b

def pointC (b : B) (f : Bool) : Pt (Centre (D.commutant L y)) := Centre.point _ (commutes_point y o b f) fun _ h => Commutes.point h b f

def tC (j : J) : Centre (D.commutant L y) := .mk _ (commutes_t y o j) fun _ h => Commutes.t h j

def segreC (j : J) : Matrix (Fin 2) (Fin 2) (Centre (D.commutant L y)) := (pointC y o (D.pencil j).a (D.pencil j).flavour).segre
  ((pointC y o (D.pencil j).b (D.pencil j).flavour).turn (D.scalarC L y ⟨D.i, D.on_i, D.norm_i⟩ ^ (D.pencil j).n))

def zC (j : J) (k : Fin 2) : Centre (D.commutant L y) := segreC y o j 0 k + tC y o j * segreC y o j 1 k

@[simp] theorem val_segreC (j k l) : Centre.val (segreC y o j k l) = D.segre L.toJets (y ·) j k l := by
  rw [segreC, Pt.segre_map, Pt.turn_map, map_pow]; rfl

@[simp] theorem val_centreElement (j k) : Centre.val (zC y o j k) = D.z L.toJets (y ·) j k := by rw [zC, map_add, map_mul, val_segreC, val_segreC]; rfl

theorem commutes_eqn (b) : D.Commutes L y (D.eqn L.toJets (y ·) b) :=
  (D.commutant L y).sub_mem (commutes_fine y o (y b) gaussPoint.η) (commutes_point y o b false _ (.inr (.inr rfl)))
theorem commutes_segre (j k l) : D.Commutes L y (D.segre L.toJets (y ·) j k l) := by rw [← val_segreC y o]; exact (segreC y o j k l).val_mem
theorem commutes_z (j k) : D.Commutes L y (D.z L.toJets (y ·) j k) := by rw [← val_centreElement y o]; exact (zC y o j k).val_mem

theorem left_param (b f) : leftOn L.toJets (off_chart o (.inl b)) (bif f then 0 else constOn K _ Tate.t) = L.left (algebraMap Cl _ (param f)) := by
  cases f; exacts [rfl, by simp [param]]

theorem lies (b f) : (D.point L.toJets (y ·) b f).Lies (L.left (algebraMap Cl _ (param f))) :=
  left_param o b f ▸ (D.isIsogeny_lift b le_rfl).lies gaussPoint (commute_homs y o b) f

theorem sq_eq (b) : (D.point L.toJets (y ·) b false).η ^ 2 = (finePoint L.toJets (y b)).η ^ 2 := by
  have := lies y o b false
  rw [left_const _ (y b)] at this
  exact this.trans (gaussPoint_lies.map (L.fineHom (y b).isFn)).symm

theorem segre_mul_adj (j) : D.segre L.toJets (y ·) j * adj (D.segre L.toJets (y ·) j) = 0 ∧ adj (D.segre L.toJets (y ·) j) * D.segre L.toJets (y ·) j = 0 := by
  have l (b f) : (pointC y o b f).Lies (D.scalarC L y (constOn K _ (param f))) := Centre.lies (lies y o b f)
  have ⟨p, q⟩ := D.ringHom_integralOperators_equations (D.scalarC L y) j
  have {A E : Type} [CommRing A] [Ring E] (f : A →+* E) {m : Matrix (Fin 2) (Fin 2) A} (e : m.det = 0) {M} (k : ∀ i j, f (m i j) = M i j) :
      M * adj M = 0 ∧ adj M * M = 0 := by
    rw [Matrix.det_fin_two, sub_eq_zero] at e
    simp [← Matrix.ext_iff, Matrix.mul_apply, adj, ← k, -map_mul, ← map_mul, mul_comm, e, -Matrix.cons_mul]
  exact this _ ((l _ _).det_segre ((l _ _).turn p q)) (val_segreC y o j)

end SteinbergRankThree.Isogeny.TwistData₂
