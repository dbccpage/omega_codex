import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.Basic
import Gln.GaussianModel.FormsAsCovers.Sheaf.Irregularity.KoszulLength

noncomputable section
namespace FormsAsCovers.Summit.Model
open CategoryTheory Limits Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes RamanujanBound.Free Finset

variable {G B S G' B' S' α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} (𝔸 : Axes 𝒜 r) {𝔸' : Axes 𝒜' r'}
  {R : Type} [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R)) [Fintype α] {g : G}

def block (a : α → G) (b : β → G) (x : β → α → B) : (∀ i, M.obj (a i)) →ₗ[R] ∀ j, M.obj (b j) := .pi fun j => ∑ i, (M.act (a i) (b j) (x j i)).hom ∘ₗ .proj i

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
@[simp] theorem block_apply (a : α → G) (b : β → G) (x v j) : block M a b x v j = ∑ i, M.act (a i) (b j) (x j i) (v i) := by simp [block]

abbrev koszul (a : Finset (Fin (r + 1)) → G) := block M a a fun U T => (Koszul.coef 𝔸.cen U T).1

theorem koszul_apply (a v U) : koszul 𝔸 M a v U = ∑ i ∈ U, Koszul.sign i U • M.act _ (a U) (𝔸.x i) (v (U.erase i)) := by
  simp only [block_apply, Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine sum_comm.trans (sum_congr rfl fun i _ => (Fintype.sum_eq_single (U.erase i) fun T n => by simp [n.symm]).trans ?_)
  rw [ite_eq_left rfl, AddSubgroupClass.coe_zsmul, map_zsmul]; rfl

def IsExactAt (g : G) : Prop := Function.Exact (koszul 𝔸 M (g + #· • 𝔸.h)) (koszul 𝔸 M (g + #· • 𝔸.h))

variable {𝔸 M}

theorem of_koszul {V} (F : (affine 𝔸).Elements (fun n : ℤ => g + n • 𝔸.h) M V) (n : ℤ) (v T) :
    F.of (n + ∑ _ ∈ T, 1 : ℤ) (koszul 𝔸 M (fun T => g + (n + ∑ _ ∈ T, 1) • 𝔸.h) v T) = Koszul.d (coords 0 r).val (fun T => F.of (n + ∑ _ ∈ T, 1 : ℤ) (v T)) T := by
  rw [koszul_apply, Koszul.d_apply, map_sum]
  refine sum_congr rfl fun i m => ?_
  have k : (coords 0 r).val i ∈ (Sp 0 r).deg (n + ∑ _ ∈ T, 1 - (n + ∑ _ ∈ T.erase i, 1) : ℤ) := by
    rw [sum_erase_eq_sub m, add_sub_add_left_eq_sub, sub_sub_cancel]; exact (coords 0 r).mem i
  rw [map_zsmul, ← F.of_act (a := (n + ∑ _ ∈ T.erase i, 1 : ℤ)) (b := (n + ∑ _ ∈ T, 1 : ℤ)) k, affine_coords]

theorem koszul_koszul (v) : koszul 𝔸 M (g + #· • 𝔸.h) (koszul 𝔸 M (g + #· • 𝔸.h) v) = 0 := by
  obtain ⟨V, ⟨F⟩⟩ : ∃ V, Nonempty ((affine 𝔸).Elements (fun n : ℤ => g + n • 𝔸.h) M V) := ⟨_, ⟨rayElements 𝔸 M g (𝟭 _)⟩⟩
  suffices ∀ a, (a = fun T => g + (0 + ∑ _ ∈ T, 1 : ℤ) • 𝔸.h) → ∀ v, koszul 𝔸 M a (koszul 𝔸 M a v) = 0 from this _ (by simp) v
  rintro _ rfl v
  exact funext fun T => F.injective (0 + ∑ _ ∈ T, 1 : ℤ) (by simp only [of_koszul, Koszul.d_d, Pi.zero_apply, map_zero])

theorem good_iff_exact : (∀ n : ℕ, 𝔸.Good M (g + n • 𝔸.h)) ↔ ∀ n : ℕ, IsExactAt 𝔸 M (g + n • 𝔸.h) := by
  obtain ⟨V, ⟨F⟩⟩ : ∃ V, Nonempty ((affine 𝔸).Elements (fun n : ℤ => g + n • 𝔸.h) M V) := ⟨_, ⟨rayElements 𝔸 M g (𝟭 _)⟩⟩
  refine (good_iff_koszul F).trans (forall_congr' fun n => ?_)
  refine .trans ?_ (congrArg (fun a => Function.Exact (koszul 𝔸 M a) (koszul 𝔸 M a))
    (show (fun T => g + (n + ∑ _ ∈ T, 1 : ℤ) • 𝔸.h) = _ by simp [add_smul, add_assoc])).to_iff
  have inj (T : Finset (Fin (r + 1))) := F.injective (n + ∑ _ ∈ T, 1 : ℤ)
  refine ⟨fun h v => ⟨fun z => ?_, ?_⟩, fun h p c m z => ?_⟩
  · obtain ⟨Q, mem, fix, mul⟩ := FormsAsCovers.Sheaf.exists_parts V
    let c T := F.of (n + ∑ _ ∈ T, 1 : ℤ) (v T)
    have part (p : ℕ) := h p (fun T => if #T = p then c T else 0) (by constructor <;> intro T <;> first | exact fun n => ite_eq_right n | (split; exacts [F.of_mem .., zero_mem _])) <|
      funext fun T => by
        have := (of_koszul F n v T).symm.trans ((congrArg _ (congrFun z T)).trans (map_zero _))
        rw [Koszul.d_apply] at this ⊢
        by_cases e : #T - 1 = p
        exacts [(sum_congr rfl fun i m => by rw [card_erase_of_mem m, ite_eq_left e]; rfl).trans this, sum_eq_zero fun i m => by simp [m, e]]
    choose b e using part
    obtain ⟨b, e⟩ : ∃ b, Koszul.d (coords 0 r).val b = c := ⟨∑ p ∈ range (r + 2), b p, funext fun T => by
      rw [map_sum, sum_congr rfl fun p _ => show Koszul.d (coords 0 r).val (b p) = _ from e p]
      simp [show #T < r + 2 by simpa [Nat.lt_succ_iff] using T.card_le_univ]⟩
    choose w q using fun T => F.mem_deg.1 (mem (n + ∑ _ ∈ T, 1 : ℤ) (b T))
    refine ⟨w, funext fun T => inj T ?_⟩
    rw [of_koszul, ← fix _ _ (F.of_mem _ (v T)), show F.of _ (v T) = _ from (congrFun e T).symm, Koszul.d_apply, Koszul.d_apply, map_sum]
    refine sum_congr rfl fun i m => ?_
    rw [map_zsmul, q, ← mul _ _ _ ((coords 0 r).mem i)]
    congr 3; change (_ + 1 : ℤ) = _; rw [sum_erase_eq_sub m]; ring
  · rintro ⟨w, rfl⟩; exact funext fun T => inj T (by simp only [of_koszul, Koszul.d_d, Pi.zero_apply, map_zero])
  · obtain ⟨v, rfl⟩ : ∃ v : ∀ T, M.obj _, (fun T => F.of (n + ∑ _ ∈ T, 1 : ℤ) (v T)) = c := by
      choose v q using fun T => F.mem_deg.1 (m.mem T); exact ⟨v, funext q⟩
    obtain ⟨w, rfl⟩ := (h v).1 (funext fun T => inj T ((of_koszul F ..).trans ((congrFun z T).trans (map_zero _).symm)))
    exact ⟨_, funext fun T => (of_koszul F n w T).symm⟩

theorem good_res (f : AxesMap 𝔸' 𝔸) (h : ∀ a, ∃ n : ℕ, 𝔸.Good M (f.deg (n • 𝔸'.h + a))) {a} (k : 𝔸.Good M (f.deg a)) : 𝔸'.Good ((f.res R).obj M) a := by
  obtain ⟨L, u, i, s, s'⟩ := f.exists_local ((HomologicalComplex.single _ (.up ℤ) 0).obj M)
  have iso {a} (k : 𝔸.Good M (f.deg a)) j : IsIso ((PartCohomology 𝒜' R a j).map ((f.restrictComplex₂ R).map u)) := (saturated_iff_of_isoMod i (s _)).1 k j
  refine ((saturated_iff_of_isoMod (fun j => ?_) (s' a)).2 (iso k)).of_iso ((HomologicalComplex.singleMapHomologicalComplex (f.res R) (.up ℤ) 0).app M)
  generalize (f.restrictComplex₂ R).map u = v at iso
  have tor (N : GrMod 𝒜' (ModuleCat.{0} R)) (z : ∀ a, IsIso ((GrMod.eval 𝒜' _ a).map (HomologicalComplex.homologyMap v j)) → IsZero (N.obj a)) : 𝔸'.torsion R N :=
    fun i a m => (h a).imp fun n k b => by
      obtain rfl | e := eq_or_ne (n • 𝔸'.h + a) b
      · exact (ModuleCat.subsingleton_of_isZero (z _ ((NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso (GrMod.eval 𝒜' _ _))
          ((HomologicalComplex.shortComplexFunctor _ _ j).map v)).1 (iso k j)))).elim ..
      · rw [GrMod.act_of_ne _ (SetLike.pow_mem_graded n (𝔸'.mem i)) e]; rfl
  exact ⟨tor _ fun a _ => (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (GrMod.eval 𝒜' _ a) _),
    tor _ fun a _ => (isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (GrMod.eval 𝒜' _ a) _)⟩

theorem pow_mem_trans {x : B} {z : Fin (r + 1) → B} (cen : ∀ i y, Commute (z i) y) (central : ∀ y, Commute x y) (h : ∃ n : ℕ, x ^ n ∈ Ideal.span (.range z)) {s : Set B}
    (k : ∀ i, ∃ n : ℕ, z i ^ n ∈ Ideal.span s) : ∃ n : ℕ, x ^ n ∈ Ideal.span s := by
  obtain ⟨n, m⟩ := h
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  choose p k using k
  suffices ∀ N (q : Fin (r + 1) → ℕ) (y : B), ∑ j, q j ≤ N → (∀ j, z j ^ q j * y ∈ Ideal.span s) → (x ^ n) ^ N * y ∈ Ideal.span s from
    ⟨_, by simpa [← pow_mul] using this _ p 1 le_rfl (by simpa)⟩
  intro N; induction N with intro q y l h
  | zero => simpa [show q 0 = 0 by simp_all] using h 0
  | succ N ih =>
    by_cases! z : ∃ j, q j = 0; exact let ⟨j, z⟩ := z; Ideal.mul_mem_left _ _ (by simpa [z] using h j)
    rw [pow_succ, mul_assoc]; nth_rw 2 [← e]; rw [Finset.sum_mul, Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [mul_assoc, (((central (c j)).pow_left n).pow_left N).left_comm]
    refine Ideal.mul_mem_left _ _ (ih (fun a => if a = j then q a - 1 else q a) _
      (Nat.le_of_lt_succ ((Finset.sum_lt_sum (by grind) ⟨j, by grind⟩).trans_le l)) fun a => ?_)
    split
    · subst a; rw [← mul_assoc, pow_sub_one_mul (z j)]; exact h j
    · rw [((cen a _).pow_left _).left_comm]; exact Ideal.mul_mem_left _ _ (h a)

end FormsAsCovers.Summit.Model

namespace FormsAsCovers.Tests.Filtration
open CategoryTheory Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes
variable {P P' A A' : Type} [Ring A] [Ring A'] {S : Space P} {S' : Space P'} {d d' : ℕ} (F : Filtration S d A) {F' : Filtration S' d' A'} {H : S.Convex} {H' : S'.Convex}
  {a b c g : S.under H} {s t : A}

class IsWhole : Prop where
  zero : F.X = 0

variable {C : Type*} [Category C] [Preadditive C]

variable {F} in
@[reassoc] theorem act_of (M : GrMod (F.deg H) C) (m : s ∈ F.sec ↑(b - a)) (n : t ∈ F.sec ↑(c - b)) :
    M.act a b (F.of (b - a) s) ≫ M.act b c (F.of (c - b) t) = M.act a c (F.of (c - a) (t * s)) := by rw [M.act_comp (of_mem ..), of_mul n m (sub_add_sub_cancel ..)]

theorem mul_mem_sub (m : s ∈ F.sec ↑(b - a)) (n : t ∈ F.sec ↑(c - b)) : t * s ∈ F.sec ↑(c - a) := by simpa using F.mul n m

theorem one_mem_sub (a : S.under H) : 1 ∈ F.sec ↑(a - a) := F.one (by simp)

variable {F} in
theorem of_sum {ι : Type} {I : Finset ι} {s : ι → A} (m : ∀ i ∈ I, s i ∈ F.sec g) : F.of g (∑ i ∈ I, s i) = ∑ i ∈ I, F.of g (s i) := by
  induction I using Finset.cons_induction with
  | empty => simpa using of_add (zero_mem (F.sec g)) (zero_mem _)
  | cons i I _ ih => rw [Finset.forall_mem_cons] at m; rw [Finset.sum_cons, Finset.sum_cons, of_add m.1 (sum_mem m.2), ih m.2]

theorem _root_.FormsAsCovers.Tests.Space.eventually_convex (a : S.under H) : ∀ᶠ n : ℕ in .atTop, (n • S.polar H + a).1 ∈ S.Convex := let ⟨c, k, _⟩ := a.2
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun n l => by
    convert add_mem k (S.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; change n • H.1 + a.1 = _; module

variable [F.IsWhole]

def value : F.Alg H →+* A := Ideal.Quotient.lift _ (Rees.val _) fun _ m => by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 m
  simp [IsWhole.zero]

variable {F}

theorem value_of (m : s ∈ F.sec g) : F.value (F.of g s) = s := by rw [of_eq m]; exact Rees.val_of ..

theorem value_mem {x} (h : x ∈ F.deg H g) : F.value x ∈ F.sec g := by obtain ⟨s, m, rfl⟩ := exists_of h; rwa [value_of m]

theorem of_value {x} (h : x ∈ F.deg H g) : F.of g (F.value x) = x := by obtain ⟨s, m, rfl⟩ := exists_of h; rw [value_of m]

variable (F F' H H') in
structure Map where
  deg : S.under H →+ S'.under H'
  ring : A →+* A'
  mem {g : S.under H} {s} : s ∈ F.sec g → ring s ∈ F'.sec (deg g)

namespace Map
variable (f : F.Map F' H H')

def alg : F.Alg H →+* F'.Alg H' := (DirectSum.toSemiring (A := (F.deg H ·)) (fun g => .mk' (fun x => F'.of (f.deg g) (f.ring (F.value x.1))) fun x y => by
    simpa using of_add (f.mem (value_mem x.2)) (f.mem (value_mem y.2))) (by simpa using of_one)
  fun x y => by simpa using of_mul (f.mem (value_mem x.2)) (f.mem (value_mem y.2)) rfl).comp (DirectSum.decomposeRingEquiv (F.deg H)).toRingHom

theorem alg_of (m : s ∈ F.sec g) : f.alg (F.of g s) = F'.of (f.deg g) (f.ring s) := by
  rw [alg, RingHom.comp_apply, show (DirectSum.decomposeRingEquiv (F.deg H)).toRingHom (F.of g s) = _ from DirectSum.decompose_of_mem _ (of_mem g s),
    DirectSum.toSemiring_of]
  exact congrArg (fun s => F'.of _ (f.ring s)) (value_of m)

theorem alg_mem (g x) (h : x ∈ F.deg H g) : f.alg x ∈ F'.deg H' (f.deg g) := by obtain ⟨s, m, rfl⟩ := exists_of h; exact f.alg_of m ▸ of_mem ..

abbrev res (M : GrMod (F'.deg H') C) : GrMod (F.deg H) C := M.restrict f.deg f.alg f.alg_mem

theorem res_act (M : GrMod (F'.deg H') C) (m : s ∈ F.sec ↑(b - a)) :
    (f.res M).act a b (F.of (b - a) s) = M.act (f.deg a) (f.deg b) (F'.of (f.deg b - f.deg a) (f.ring s)) := by
  rw [GrMod.restrict_act _ _ _ _ (of_mem ..), f.alg_of m, map_sub]

structure IsProper : Prop where
  central (x : Subring.center A) : f.ring x ∈ Subring.center A'
  spans : ∃ (n : ℕ) (z : Fin (d + 1) → Subring.center A), (∀ i, (z i).1 ∈ F.sec H) ∧ ∀ s ∈ F'.sec ↑(n • S'.polar H'),
    ∃ b : _ → A', (∀ i, b i ∈ F'.sec ↑(n • S'.polar H' - f.deg (S.polar H))) ∧ ∑ i, b i * f.ring (z i) = s

variable {f} (h : f.IsProper)
include h

theorem IsProper.commute {x : Subring.center A} (m : x.1 ∈ F.sec g) (y) : Commute (f.alg (F.of g x)) y :=
  f.alg_of m ▸ (Subring.mem_center_iff.1 (F'.cen _ ⟨_, h.central x⟩).2 y).symm

theorem IsProper.commute_x (i y) : Commute (f.alg ((F.axes H).x i)) y := by
  obtain ⟨x, -, m, e⟩ := (F.exists_params (g' := S.polar H) H.2).choose_spec.2.1
  exact (show (F.axes H).x i = _ from e i) ▸ h.commute (m i) y

abbrev IsProper.axes : AxesMap (F.axes H) (F'.axes H') := ⟨f.deg, f.alg, f.alg_mem, h.commute_x, fun j => by
  obtain ⟨n, z, m, k⟩ := h.spans
  obtain ⟨s, l, e⟩ := exists_of (SetLike.pow_mem_graded n ((F'.axes H').mem j))
  obtain ⟨b, p, rfl⟩ := k s l
  have q i := f.mem (g := S.polar H) (m i)
  refine Summit.Model.pow_mem_trans (fun i => h.commute (g := S.polar H) (m i)) ((F'.axes H').central j) ⟨n, ?_⟩ fun i => ?_
  · refine e ▸ Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => F'.of (n • S'.polar H' - f.deg (S.polar H)) (b i), .trans ?_ (of_sum fun i _ => ?_).symm⟩
    exacts [Finset.sum_congr rfl fun i _ => f.alg_of (g := S.polar H) (m i) ▸ (of_mul (p i) (q i) (sub_add_cancel ..)).symm, by simpa using! F'.mul (p i) (q i)]
  · refine ((F.rich H).irrelevant 1 one_pos (F.of (S.polar H) (z i)) (by rw [one_smul]; exact of_mem ..)).imp fun n m => ?_
    simpa only [map_pow, Ideal.map_span, ← Set.range_comp] using! Ideal.mem_map_of_mem f.alg m⟩

theorem IsProper.good {R : Type} [Ring R] {M : GrMod (F'.deg H') (ModuleCat.{0} R)} (k : ∀ g : S.under H, g.1 ∈ S.Convex → (F'.axes H').Good M (f.deg g))
    (c : g.1 ∈ S.Convex) : (F.axes H).Good (f.res M) g :=
  Summit.Model.good_res h.axes (fun a => (Space.eventually_convex a).exists.imp fun _ => k _) (k g c)

end Map
end FormsAsCovers.Tests.Filtration
