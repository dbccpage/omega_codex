import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.CommutingOperators
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.SegreRowKernel
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.SumsIntersections
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny.TwistData₂
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {B J P Γ H ι : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H} [Tate] {D : TwistData₂ K B J} {y : B → Character P Γ} {G : Type*} [AddCommMonoid G]
  {T T' : G → Submodule (UnitBallSubring₆ K) L.Fun} {d : B → G} {e : G} [LinearOrder ι] [Fintype ι]

theorem isNext (o : ∀ k, Disjoint (D.sites k) L.allSites) (T : G → Submodule (UnitBallSubring₆ K) L.Fun) (c j) :
    IsNext (zC y o j) (fun a => spread (D.z L.toJets (y ·)) (T a) c) fun a => spread (D.z L.toJets (y ·)) (T a) (c + .single j 1) := fun _ _ => by
  simp only [Centre.smul_def, val_centreElement]; exact mem_spread_succ fun _ _ => (commutes_z y o ..).z

namespace Fits
variable (h : D.Fits L y T d)
include h

theorem deg_left {k} (a : integralOperatorsOn K (D.sites k)) : HasDeg T (L.left a.1) 0 := h.left (a.2.1.mono (Set.subset_iUnion ..)) a.2.2

theorem deg_scalar (a : integralOperatorsOn K ∅) : HasDeg T (L.left a.1) 0 := h.left (a.2.1.mono (Set.empty_subset _)) a.2.2

theorem deg_t (j) : HasDeg T (L.left (D.t j)) 0 := h.deg_left ⟨_, (D.diffuse j).on_sites, (D.diffuse j).norm_le⟩

theorem isPoint (b f) : IsPoint T (L.left (algebraMap Cl _ (param f))) (D.point L.toJets (y ·) b f) (d b) :=
  left_param h.avoid b f ▸ (D.isIsogeny_lift b le_rfl).isPoint (Q := gaussPoint) (commute_homs y h.avoid b) h.deg_left (h.net b).isPencil f

theorem deg_x (b f) : ∀ k, HasDeg T ((D.point L.toJets (y ·) b f).x k) (d b) :=
  Fin.forall_fin_two.2 ⟨(h.isPoint b f).pencil.left, (h.isPoint b f).pencil.right⟩

theorem deg_η (b f) : HasDeg T (D.point L.toJets (y ·) b f).η (2 • d b) := (h.isPoint b f).deg

theorem isRankOne (j) : IsRankOne T (segreC y h.avoid j) (2 • (d (D.pencil j).a + d (D.pencil j).b)) := by
  have p (b f) : IsPoint T (D.scalarC L y (constOn K _ (param f))) (pointC y h.avoid b f) (d b) := Centre.isPoint (h.isPoint b f)
  have n (f) : 4 * (1 - param f ^ 2) ≠ 0 := by
    cases f <;> simp only [param, Bool.cond_true, Bool.cond_false]; exacts [mod_cast by simpa [sub_eq_zero] using Tate.sq_ne.symm, by simp]
  have w (f) : IsParam T (D.scalarC L y (constOn K _ (param f))) (D.scalarC L y (constOn K _ (4 * (1 - param f ^ 2))⁻¹)) :=
    ⟨h.deg_scalar _, h.deg_scalar _, by
      simpa only [map_mul, map_sub, map_pow, map_ofNat, _root_.map_one] using congr(D.scalarC L y (constOn K _ $(inv_mul_cancel₀ (n f))))⟩
  have ⟨u, v⟩ := D.ringHom_integralOperators_equations (D.scalarC L y) j
  exact (w _).segre (p ..) ((p ..).turn (HasDeg.pow (f := D.scalarC L y _) (h.deg_scalar _) _).cast u v)

theorem isRow (j) : IsRow T (segreC y h.avoid j) (zC y h.avoid j) (2 • (d (D.pencil j).a + d (D.pencil j).b)) := by
  refine ⟨h.isRankOne j, ⟨tC y h.avoid j, h.deg_t j, fun _ => rfl⟩, fun a s m p q => ?_⟩
  obtain ⟨g, o, l, e⟩ := (D.diffuse j).shift
  have u := (Jets.Off.of_on o (off_chart h.avoid _)).left_apply
  have v := (Jets.Off.of_on (D.diffuse j).on_sites (off_chart h.avoid _)).left_apply
  refine (h.isRankOne j).no_kernel (t := tC y h.avoid j) (h.deg_t j) (L.left g) (fun s e => Jets.Fun.ext fun z => by simpa [u] using congr($e z))
    (fun _ m => (h.deg_left ⟨_, o, l⟩).mem m) (fun i k s => ?_) (fun s => ?_) ?_ (h.finite a) m (Fin.forall_fin_two.2 ⟨p, q⟩)
  · simp only [Centre.smul_def, val_segreC]
    exact LinearMap.congr_fun (commute_segre (fun _ => commute_left_point y h.avoid o nofun) j i k).eq s
  · change L.left g (L.left (D.t j) s) = L.left (D.t j) (L.left g s) + L.left g s
    ext z : 1; simp [u, v, ← mul_assoc, e, add_mul]
  · convert Lam.Full.iInf fun z => .ker_op (L.jetAt z); ext; simp [Jets.Fun.ext_iff]

theorem deg_segre (j k l) : HasDeg T (D.segre L.toJets (y ·) j k l) (2 • (d (D.pencil j).a + d (D.pencil j).b)) :=
  val_segreC y h.avoid .. ▸ (h.isRankOne j).deg k l

theorem deg_z (j k) : HasDeg T (D.z L.toJets (y ·) j k) (2 • (d (D.pencil j).a + d (D.pencil j).b)) := val_centreElement y h.avoid .. ▸ (h.isRow j).deg_row k

theorem areRoots : AreRoots T (fun b => (centreFinePoint y h.avoid b).x) (fun b => (centreFinePoint y h.avoid b).η) (fun b => (pointC y h.avoid b false).η) d := by
  refine ⟨fun b => IsPencil.isNet (Centre.isPencil (h.net b).isPencil) (.all ..), h.deg, fun b => h.deg_η b false,
    fun b => Centre.val_injective (by rw [map_pow, map_pow]; exact sq_eq y h.avoid b), fun b k => ?_⟩
  have n : 4 * (1 - (Tate.t : Cl) ^ 2) ≠ 0 := mod_cast by simpa [sub_eq_zero] using Tate.sq_ne.symm
  obtain ⟨Φ, l, c, e⟩ := (D.isIsogeny_lift b le_rfl).exists_deriv (Q := gaussPoint) (commute_homs y h.avoid b) (r := algebraMap Cl _ Tate.t)
    (w := algebraMap Cl _ (4 * (1 - Tate.t ^ 2))⁻¹) (left_const _ (y b) _)
    (by simpa only [map_mul, map_sub, map_pow, map_ofNat, _root_.map_one] using congrArg (algebraMap Cl (gaussians Clˣ)) (inv_mul_cancel₀ n)) h.deg_left
    (by have := h.deg_scalar (constOn K _ (4 * (1 - Tate.t ^ 2))⁻¹); erw [left_const _ (y b)] at this; exact this) ((h.net b).deg 0) ((h.net b).deg 1) k
  refine ⟨Φ.toAddMonoidHom, l, fun s => ⟨fun a => ?_, fun a n => ?_, (LinearMap.congr_fun e s).trans ?_⟩⟩
  · exact LinearMap.congr_fun (c _ (fun x => (commute_left_fine h.avoid x.2.1 ..).symm) fun _ => Jets.commute_fine_fine ..).eq s
  · exact LinearMap.congr_fun (c _ (fun x => (commute_left_point y h.avoid (b := a) x.2.1 (by simpa using n.symm) false _ (.inr (.inr rfl))).symm)
      fun _ => ((commutes_fine y h.avoid ..).point a false _ (.inr (.inr rfl))).symm).eq s
  · rw [Centre.smul_def, map_pow, map_pow, ← Pt.map_x _ (L.fineHom _), ← Pt.map_x _ Centre.val]; rfl

abbrev solved : Finset B → G → Submodule (UnitBallSubring₆ K) L.Fun :=
  Isogeny.solved T (fun b => (centreFinePoint y h.avoid b).η) (fun b => (pointC y h.avoid b false).η) d

theorem mem_solved {S a s} : s ∈ h.solved S a ↔ s ∈ T (a + ∑ b ∈ S, 2 • d b) ∧ ∀ b ∈ S, D.eqn L.toJets (y ·) b s = 0 := Isogeny.mem_solved

theorem twist_le (a c) : D.twist L.toJets (y ·) (T a) c ≤ T (a + Finsupp.linearCombination ℕ (fun j => 2 • (d (D.pencil j).a + d (D.pencil j).b)) c) :=
  spread_le (U := fun c => T (a + Finsupp.linearCombination ℕ _ c)) (by simp) (fun _ j k _ m => (h.deg_z j k).mem m (by simp [add_assoc])) c

theorem syzygy {j c a} {s : Fin 2 → L.Fun} (m : ∀ k, s k ∈ D.twist L.toJets (y ·) (T a) c) (e : ∑ l, D.z L.toJets (y ·) j l (s l) = 0) (k) :
    ∑ l, D.segre L.toJets (y ·) j k l (s l) = 0 := by
  simpa [Centre.smul_def] using (h.isRow j).syzygy (h.twist_le a c (m 0)) (h.twist_le a c (m 1)) (by simpa [Centre.smul_def] using e) k

variable [Fintype B] [Fintype J]

theorem twist_eq (a) : D.twist L.toJets (y ·) (T (a + D.margin d)) =
    spread (D.z L.toJets (y ·)) (h.solved .univ (a + ∑ j, 2 • 2 • (d (D.pencil j).a + d (D.pencil j).b))) :=
  congrArg (spread _) (by ext; simp [h.mem_solved, solutions, margin, add_assoc, smul_smul])

theorem inherits (S : Finset J) (c : J →₀ ℕ) (o : ∀ j ∉ S, c j = 0) : Inherits (Centre (D.commutant L y)) T fun a =>
    spread (D.z L.toJets (y ·)) (h.solved .univ (a + ∑ j ∈ S, 2 • 2 • (d (D.pencil j).a + d (D.pencil j).b))) c :=
  have i : Inherits (Centre (D.commutant L y)) T fun a => spread (D.z L.toJets (y ·)) (h.solved .univ a) 0 := by simpa using h.areRoots.inherits _
  i.trans (IsRow.several (N := fun c a => spread _ (h.solved .univ a) c) (fun j => (h.isRow j).inherit i) (isNext h.avoid _) S c o)

theorem eqn_exact {S : Finset B} {b} (n : b ∉ S) (ε : ℤˣ) {a s} (m : s ∈ T (a + 2 • d b + D.margin d)) (k : ∀ c ∈ S, D.eqn L.toJets (y ·) c s = 0)
    (e : ((finePoint L.toJets (y b)).η - ε.1 • (D.point L.toJets (y ·) b false).η) s = 0) : ∃ r ∈ T (a + D.margin d),
    (∀ c ∈ S, D.eqn L.toJets (y ·) c r = 0) ∧ ((finePoint L.toJets (y b)).η + ε.1 • (D.point L.toJets (y ·) b false).η) r = s := by
  classical
  obtain ⟨w, f⟩ : ∃ w, D.margin d = w + ∑ c ∈ S.cons b n, 2 • d c := ⟨_, by rw [margin, ← Finset.sum_compl_add_sum (S.cons b n), ← add_assoc]⟩
  rw [f, Finset.sum_cons] at m ⊢
  obtain ⟨r, o, g⟩ := (h.areRoots.exact (h.areRoots.inherits S) n (ε = -1) (a + w) s).1 ⟨h.mem_solved.2 ⟨regrade m, k⟩, by
    obtain rfl | rfl := Int.units_eq_one_or ε <;> simp at e <;> exact e⟩
  refine ⟨r, regrade (h.mem_solved.1 o).1, (h.mem_solved.1 o).2, ?_⟩
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [← sub_eq_add_neg] <;> exact g

theorem segre_exact {j} {c : J →₀ ℕ} (n : c j = 0) {M} (k : M = D.segre L.toJets (y ·) j ∨ M = adj (D.segre L.toJets (y ·) j)) {a} {s : Fin 2 → L.Fun}
    (m : ∀ k, s k ∈ D.twist L.toJets (y ·) (T (a + 2 • (d (D.pencil j).a + d (D.pencil j).b) + D.margin d)) c) (e : ∀ k, ∑ l, M k l (s l) = 0) :
    ∃ r : Fin 2 → L.Fun, (∀ k, r k ∈ D.twist L.toJets (y ·) (T (a + D.margin d)) c) ∧ ∀ k, ∑ l, adj M k l (r l) = s k := by
  classical
  simp only [h.twist_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← add_assoc] at m ⊢
  have x (b z) := (((h.isRow j).inherit (h.inherits (Finset.univ.erase j) c (by simpa))).exact b a s).1 ⟨m, z⟩
  obtain rfl | rfl := k <;> [refine (x false ?_).imp fun r => .imp_right fun e => ?_; refine (x true ?_).imp fun r => .imp_right fun e => ?_] <;>
    simpa [funext_iff, adj, Centre.smul_def] using e

theorem twist_net {q : ι → L.End} (n : IsNet T q e) (k : ∀ i, D.Commutes L y (q i)) (c) :
    IsNet (fun a => D.twist L.toJets (y ·) (T (a + D.margin d)) c) q e := by
  have := (h.inherits .univ c (by simp)).net (E := D.commutant L y) (q := fun i => ⟨q i, k i⟩) ⟨fun _ _ => Subtype.ext (n.1 ..), n.2, n.3⟩
  simp only [h.twist_eq]; exact ⟨n.1, this.2, this.3⟩

theorem twist_pencil (a j c) :
    KosExact (D.z L.toJets (y ·) j) fun S => D.twist L.toJets (y ·) (T (a + D.margin d)) (c + .single j S.card) := by
  have r := (h.isRow j).inherit (h.inherits .univ c (by simp))
  simp only [← h.twist_eq] at r
  let M (n a) := D.twist L.toJets (y ·) (T (a + D.margin d)) (c + .single j n)
  have n (n) : IsNext (zC y h.avoid j) (M n) (M (n + 1)) := by
    have := isNext (y := y) h.avoid (fun a : G => T (a + D.margin d) ⊓ D.solutions (UnitBallSubring₆ K) L.toJets (y ·)) (c + .single j n) j
    simpa only [M, twist, Finsupp.single_add, ← add_assoc] using this
  have r : IsRow (M 0) (segreC y h.avoid j) (zC y h.avoid j) (2 • (d (D.pencil j).a + d (D.pencil j).b)) := by
    simp only [M, Finsupp.single_zero, add_zero]; exact r
  have e (k s) : D.z L.toJets (y ·) j k s = zC y h.avoid j k • s := by simp [Centre.smul_def]
  have := IsRow.kosExact (V := L.Fun) (R := UnitBallSubring₆ K) (E := (Bop K)ᵐᵒᵖ) (M := M) (q := D.z L.toJets (y ·) j) r n e a
  exact this

variable (k : D.Fits L y T' d) (i : D.Fits L y (T ⊓ T') d)
include k i

omit [Fintype B] [Fintype J] in
theorem sup : D.Fits L y (T ⊔ T') d :=
  ⟨h.avoid, fun o l => (h.left o l).sup (k.left o l), fun b => (h.net b).sup (k.net b) (i.net b), fun b => (h.deg b).sup (k.deg b), fun a => by
    rw [Pi.sup_apply, ← (T a).span_eq, ← (T' a).span_eq, ← Submodule.span_union, Submodule.span_span_of_tower, Submodule.span_union]
    exact dim_sup_ne_top (h.finite a) (k.finite a)⟩

theorem twist_sup (a c) : letI b := a + D.margin d
    D.twist L.toJets (y ·) (T b ⊔ T' b) c ≤ D.twist L.toJets (y ·) (T b) c ⊔ D.twist L.toJets (y ·) (T' b) c := by
  rw [← Pi.sup_apply T, h.twist_eq, k.twist_eq, (h.sup k i).twist_eq]
  revert c
  exact spread_le (by simpa using h.areRoots.solved_sup k.areRoots i.areRoots ..) fun c j l _ m =>
    HasDeg.sup (T := spread _ _) (T' := spread _ _) (fun _ _ m => smul_mem_spread m j l) (fun _ _ m => smul_mem_spread m j l) m

theorem twist_inf (a c) : letI b := a + D.margin d
    D.twist L.toJets (y ·) (T b) c ⊓ D.twist L.toJets (y ·) (T' b) c ≤ D.twist L.toJets (y ·) (T b ⊓ T' b) c := by
  rw [← Pi.inf_apply T, h.twist_eq, k.twist_eq, i.twist_eq]
  let N {T} (h : D.Fits L y T d) (c a) := spread (D.z L.toJets (y ·)) (h.solved .univ a) c
  have r {T} (h : D.Fits L y T d) (j) := (h.isRow j).inherit (M := N h 0) (by simpa [N] using h.areRoots.inherits _)
  exact IsRow.several_inf (M := N h) (M' := N k) (N := N i) (r h) (r k) (r i) (fun j => by
      convert r (h.sup k i) j; ext a : 1; simp only [N, Pi.sup_apply, spread_zero]
      exact le_antisymm (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) (h.areRoots.solved_sup k.areRoots i.areRoots ..))
    (isNext _ _) (isNext _ _) (isNext _ _) (fun a => by simp only [N, Pi.inf_apply, spread_zero]; exact fun _ m => ⟨⟨m.1.1, m.2.1⟩, m.1.2⟩) _ c (by simp) a

end Fits
end SteinbergRankThree.Isogeny.TwistData₂
