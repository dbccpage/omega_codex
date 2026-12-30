import Gln.GaussianModel.FormsAsCovers.SheafTests.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Defs
import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes Finset

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {A : Type} [Ring A]

theorem map_koszul {C C' M M' σ : Type} [CommRing C] [CommRing C'] [AddCommGroup M] [AddCommGroup M'] [Module C M] [Module C' M'] [LinearOrder σ] (w : M →+ M')
    {x : σ → C} {y : σ → C'} (h : ∀ i m, w (x i • m) = y i • w m) (c T) : w (Koszul.d x c T) = Koszul.d y (w ∘ c) T := by
  simp [Koszul.d_apply, h]

open CategoryTheory RamanujanBound.Free in
theorem regular_of_koszul (h : ∀ (n : ℕ) (c : Finset (Fin (r + 1)) → B), (∀ T, c T ∈ 𝒜 ((n + #T) • 𝔸.h)) → Koszul.d 𝔸.cen c = 0 →
    ∃ b : _ → B, (∀ T, b T ∈ 𝒜 ((n + #T) • 𝔸.h)) ∧ Koszul.d 𝔸.cen b = c) : RegularFrom 𝔸 0 := by
  obtain ⟨V, F, w, e⟩ : ∃ (V : _) (F : (affine 𝔸).Elements (fun n : ℤ => 0 + n • 𝔸.h) (selfMod 𝒜) V) (w : V →+ B), ∀ n m, w (F.of n m) = m.1 :=
    ⟨_, rayElements 𝔸 (selfMod 𝒜) 0 (𝟭 _), GrMod.desc _ _ fun _ => AddSubgroupClass.subtype _, fun _ _ => GrMod.desc_of ..⟩
  have d := map_koszul w (x := (coords 0 r).val) (y := 𝔸.cen) fun i => F.induction (fun (n : ℤ) m => by
    have k : (coords 0 r).val i ∈ (Sp 0 r).deg (n + 1 - n : ℤ) := (add_sub_cancel_left n 1).symm ▸ (coords 0 r).mem i
    rw [← F.of_act (a := n) (b := (n + 1 : ℤ)) k, e, e, affine_coords]
    exact selfMod_act (by simpa [add_smul] using 𝔸.mem i) m) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  have bij (n : ℕ) (T : Finset (Fin (r + 1))) : Set.BijOn w (V.deg (n + ∑ _ ∈ T, 1 : ℤ)) (𝒜 ((n + #T) • 𝔸.h)) := by
    rw [show (n + #T) • 𝔸.h = 0 + (n + ∑ _ ∈ T, 1 : ℤ) • 𝔸.h by simp [add_smul]]
    refine ⟨fun _ m => ?_, fun _ a _ b q => ?_, fun x m => ⟨_, F.of_mem _ ⟨x, m⟩, e ..⟩⟩
    · obtain ⟨x, rfl⟩ := F.mem_deg.1 m; exact Set.mem_of_eq_of_mem (e ..) x.2
    · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (F.mem_deg.1 a) (F.mem_deg.1 b)
      exact congrArg _ (Subtype.ext (by rwa [e, e] at q))
  refine fun n _ => zero_add (n • 𝔸.h) ▸ (good_iff_koszul F).2 (fun n _ c m z => ?_) n
  obtain ⟨b, k, q⟩ := h n (w ∘ c) (fun T => (bij n T).1 (m.mem T)) (funext fun T => (d c T).symm.trans ((congrArg w (congrFun z T)).trans w.map_zero))
  choose b' k' q' using fun T => (bij n T).2.2 (k T)
  obtain rfl : w ∘ b' = b := funext q'
  exact ⟨b', funext fun T => (bij n T).2.1 (sum_mem fun i m => zsmul_mem (V.smul_mem' ((coords 0 _).mem i) (k' _)
    (show (1 + (n + ∑ _ ∈ T.erase i, 1) : ℤ) = _ by rw [sum_erase_eq_sub m]; ring)) _) (m.mem T) ((d b' T).trans (congrFun q T))⟩

theorem mem_span_of_koszul {N : ℕ → AddSubgroup B} {x : Fin (r + 1) → Subring.center B} {z} (m : z ∈ N (r + 1))
    (h : ∀ c : _ → B, (∀ T, c T ∈ N #T) → Koszul.d x c = 0 → ∃ b : _ → B, (∀ T, b T ∈ N #T) ∧ Koszul.d x b = c) : z ∈ Ideal.span (.range fun i => (x i).1) := by
  obtain ⟨b, -, e⟩ := h (fun T => if T = univ then z else 0) (fun T => by split <;> simp only [*, card_fin, zero_mem])
    (funext fun T => sum_eq_zero fun i _ => by simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)])
  rw [← (congrFun e univ).trans (ite_eq_left rfl), Koszul.d_apply]
  refine sum_mem fun i _ => zsmul_mem ?_ _
  rw [Subring.smul_def, smul_eq_mul, ← Subring.mem_center_iff.1 (Subtype.prop _)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

open DirectSum in
@[reducible] def gradedQuot (𝒜 : G → AddSubgroup B) [GradedRing 𝒜] (I : Ideal B) [I.IsTwoSided] (h : I.IsHomogeneous 𝒜) :
    GradedRing fun g => (𝒜 g).map (Ideal.Quotient.mk I).toAddMonoidHom where
  one_mem := ⟨1, SetLike.one_mem_graded 𝒜, rfl⟩
  mul_mem := by rintro _ _ _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; exact ⟨_, SetLike.mul_mem_graded (A := 𝒜) a b, rfl⟩
  toDecomposition := IsInternal.chooseDecomposition _ <| by
    let f g := (Ideal.Quotient.mk I).toAddMonoidHom.addSubgroupMap (𝒜 g)
    have e x : DirectSum.coeAddMonoidHom _ (DirectSum.map f (decompose 𝒜 x)) = Ideal.Quotient.mk I x := by
      induction x using Decomposition.inductionOn 𝒜 with
      | zero => rw [decompose_zero, map_zero, map_zero, map_zero]
      | homogeneous m => rw [decompose_coe, DirectSum.map_of, coeAddMonoidHom_of]; rfl
      | add _ _ a b => rw [decompose_add, map_add, map_add, map_add, a, b]
    refine ⟨(injective_iff_map_eq_zero _).2 fun z k => ?_, Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨_, e x⟩⟩
    obtain ⟨x, rfl⟩ := ((map_surjective f).2 fun _ => AddMonoidHom.addSubgroupMap_surjective _ _).comp (decompose 𝒜).surjective z
    exact DirectSum.ext fun g => Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 (h g (Ideal.Quotient.eq_zero_iff_mem.1 ((e x).symm.trans k))))

end

structure Filtration {P : Type} (Y : Space P) (d : ℕ) (A : Type) [Ring A] where
  sec : (P → ℝ) → AddSubgroup A
  one {D} : 0 ≤ D → 1 ∈ sec D
  mul {D D' s t} : s ∈ sec D → t ∈ sec D' → s * t ∈ sec (D + D')
  X : Subring.center A
  mem : X.1 ∈ sec 0
  IsChart : (P → ℝ) → (Fin (d + 1) → Subring.center A) → Prop
  params {L} : L ∈ Y.Convex → ∃ x : Fin (d + 1) → Subring.center A, IsChart L x ∧ (∀ i, (x i).1 ∈ sec L) ∧ ∀ Q ∈ Y.Convex, ∀ c e : Finset (Fin (d + 1)) → A,
    (∀ T, c T ∈ sec (Q + #T • L)) → (∀ T, e T ∈ sec (Q + #T • L)) → Koszul.d x c = X • e →
    ∃ b f : _ → A, (∀ T, b T ∈ sec (Q + #T • L)) ∧ (∀ T, f T ∈ sec (Q + #T • L)) ∧ Koszul.d x b + X • f = c
  skoda {U V s} : U ∈ Y.Convex → V ∈ Y.Convex → s ∈ sec ((d + 1) • (U ⊔ V)) →
    ∃ a ∈ sec (U + d • (U ⊔ V)), ∃ b ∈ sec (V + d • (U ⊔ V)), ∃ f ∈ sec ((d + 1) • (U ⊔ V)), a + b + X • f = s

variable {P A : Type} [Ring A] {Y : Space P} {d : ℕ}

def Space.under (H : Y.Convex) : Submodule ℝ (P → ℝ) where
  carrier := {u | ∃ c : ℝ, Y.Dominates (c • H.1) u}
  zero_mem' := ⟨0, by simp [Space.Dominates]⟩
  add_mem' := fun ⟨a, p, q⟩ ⟨b, s, t⟩ => ⟨a + b, by convert add_mem p s using 1; module, by convert add_mem q t using 1; module⟩
  smul_mem' c u := fun ⟨a, p, q⟩ => by
    obtain l | l := le_total 0 c
    · exact ⟨c * a, by convert Y.Convex.smul_mem l p using 1; module, by convert Y.Convex.smul_mem l q using 1; module⟩
    · exact ⟨-c * a, by convert Y.Convex.smul_mem (neg_nonneg.2 l) q using 1; module, by convert Y.Convex.smul_mem (neg_nonneg.2 l) p using 1; module⟩

instance (H : Y.Convex) : DecidableEq (Y.under H) := Classical.decEq _

def Space.polar (H : Y.Convex) : Y.under H := ⟨H, 1, by simpa using add_mem H.2 H.2, by simp⟩

namespace Filtration
variable (F : Filtration Y d A) (H : Y.Convex)

abbrev part (g : Y.under H) : AddSubgroup A := F.sec g

instance : SetLike.GradedMonoid (F.part H) := { one_mem := F.one le_rfl, mul_mem _ _ _ _ := F.mul }

theorem commute_of {g} (x : Subring.center A) (h y) : Commute (Rees.of (F.part H) g x h) y :=
  Rees.central (Rees.of_mem ..) (fun a => by rw [Rees.val_of]; exact (Subring.mem_center_iff.1 x.2 a).symm) y

def ideal : Ideal (Rees (F.part H)) := .span {Rees.of (F.part H) 0 F.X.1 F.mem}

instance : (F.ideal H).IsTwoSided := ⟨fun b m => by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 m
  exact Ideal.mem_span_singleton'.2 ⟨a * b, ((F.commute_of ..).right_comm _).symm⟩⟩

abbrev Alg : Type := Rees (F.part H) ⧸ F.ideal H

def deg (g : Y.under H) : AddSubgroup (F.Alg H) := (Rees.deg (F.part H) g).map (Ideal.Quotient.mk _).toAddMonoidHom

instance : GradedRing (F.deg H) := gradedQuot _ _ (Ideal.homogeneous_span _ _ fun _ e => ⟨0, e ▸ Rees.of_mem ..⟩)

variable {H} {g g' g'' : Y.under H} {a b : A}

open Classical in
def of (g : Y.under H) (a : A) : F.Alg H := if h : a ∈ F.sec g then Ideal.Quotient.mk _ (Rees.of (F.part H) g a h) else 0

variable {F}

theorem of_eq (h : a ∈ F.sec g) : F.of g a = Ideal.Quotient.mk _ (Rees.of (F.part H) g a h) := by rw [of, dite_eq_left h]

theorem of_mem (g : Y.under H) (a : A) : F.of g a ∈ F.deg H g := by unfold of; split; exacts [⟨_, Rees.of_mem .., rfl⟩, zero_mem _]

theorem exists_of {z} (h : z ∈ F.deg H g) : ∃ a ∈ F.sec g, F.of g a = z := by
  obtain ⟨x, m, rfl⟩ := h
  have k := Rees.val_mem (F := F.part H) m
  exact ⟨_, k, (of_eq k).trans (congrArg (Ideal.Quotient.mk _) (Rees.ext (Rees.of_mem ..) m (Rees.val_of ..)))⟩

theorem of_add (h : a ∈ F.sec g) (k : b ∈ F.sec g) : F.of g (a + b) = F.of g a + F.of g b := by
  rw [of_eq h, of_eq k, of_eq (add_mem h k), ← map_add]; exact congrArg _ (Rees.ext (Rees.of_mem ..) (add_mem (Rees.of_mem ..) (Rees.of_mem ..)) (by simp))

theorem of_mul (h : a ∈ F.sec g) (k : b ∈ F.sec g') (e : g + g' = g'') : F.of g'' (a * b) = F.of g a * F.of g' b := by
  rw [← e, of_eq h, of_eq k, of_eq (g := g + g') (F.mul h k), ← map_mul]
  exact congrArg _ (Rees.ext (Rees.of_mem ..) (SetLike.mul_mem_graded (Rees.of_mem ..) (Rees.of_mem ..)) (by simp))

theorem of_one : F.of (0 : Y.under H) 1 = 1 :=
  (of_eq (F.one le_rfl)).trans (congrArg (Ideal.Quotient.mk _) (Rees.ext (Rees.of_mem ..) (SetLike.one_mem_graded _) (by simp)))

theorem X_mem {D} (h : a ∈ F.sec D) : F.X • a ∈ F.sec D := zero_add D ▸ F.mul F.mem h

theorem of_X (h : a ∈ F.sec g) : F.of g (F.X • a) = 0 := (of_mul (g := 0) F.mem h (zero_add g)).trans <|
  mul_eq_zero_of_left ((of_eq F.mem).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl))) _

theorem exists_X (h : a ∈ F.sec g) (z : F.of g a = 0) : ∃ e ∈ F.sec g, a = F.X • e := by
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 ((Ideal.Quotient.eq_zero_iff_mem (I := F.ideal H)).1 (of_eq h ▸ z))
  have := DirectSum.coe_decompose_mul_add_of_left_mem (Rees.deg (F.part H)) (b := y) (j := g) (Rees.of_mem (F := F.part H) 0 F.X.1 F.mem)
  rw [zero_add, F.commute_of, e, DirectSum.decompose_of_mem_same _ (Rees.of_mem ..)] at this
  exact ⟨_, Rees.val_mem (F := F.part H) (DirectSum.decompose (Rees.deg (F.part H)) y g).2, by simpa [Subring.smul_def] using congrArg (Rees.val _) this⟩

variable (F) in
def cen (g : Y.under H) (x : Subring.center A) : Subring.center (F.Alg H) := ⟨F.of g x, Subring.mem_center_iff.2 <| Ideal.Quotient.mk_surjective.forall.2 fun y => by
  unfold of; split; exacts [((F.commute_of H x _ y).map (Ideal.Quotient.mk (F.ideal H))).symm, by simp]⟩

theorem of_koszul {x : Fin (d + 1) → Subring.center A} (h : ∀ i, (x i).1 ∈ F.sec g') {c : Finset _ → A} (m : ∀ T, c T ∈ F.sec ↑(g + #T • g')) (T) :
    Koszul.d x c T ∈ F.sec ↑(g + #T • g') ∧ F.of (g + #T • g') (Koszul.d x c T) = Koszul.d (F.cen g' <| x ·) (fun T => F.of (g + #T • g') (c T)) T := by
  let Γ : AddSubgroup (A × F.Alg H) := ((F.sec ↑(g + #T • g')).subtype.prod (.mk' (F.of (g + #T • g') ·) fun a b => of_add a.2 b.2)).range
  have : (Koszul.d x c T, Koszul.d (F.cen g' <| x ·) (fun T => F.of (g + #T • g') (c T)) T) ∈ Γ := by
    rw [Koszul.d_apply, Koszul.d_apply, prod_mk_sum]
    refine sum_mem fun i l => zsmul_mem (x := (_, _)) (K := Γ) ?_ _
    have e : g' + (g + #(T.erase i) • g') = g + #T • g' := by rw [← card_erase_add_one l]; module
    exact ⟨⟨x i * c (T.erase i), e ▸ F.mul (h i) (m _)⟩, Prod.ext rfl (of_mul (h i) (m _) e)⟩
  obtain ⟨a, e⟩ := this
  obtain ⟨p : a.1 = _, q⟩ := Prod.mk.inj e
  exact p ▸ ⟨a.2, q⟩

variable (F) in
theorem exists_params (h : g'.1 ∈ Y.Convex) : ∃ x : Fin (d + 1) → Subring.center (F.Alg H), (∀ i, (x i).1 ∈ F.deg H g') ∧
    (∃ y, F.IsChart g' y ∧ (∀ i, (y i).1 ∈ F.sec g') ∧ ∀ i, (x i).1 = F.of g' (y i)) ∧ ∀ g : Y.under H, g.1 ∈ Y.Convex →
    ∀ c : Finset _ → F.Alg H, (∀ T, c T ∈ F.deg H (g + #T • g')) → Koszul.d x c = 0 → ∃ b : _ → F.Alg H, (∀ T, b T ∈ F.deg H (g + #T • g')) ∧ Koszul.d x b = c := by
  obtain ⟨x, ch, m, ex⟩ := F.params h
  refine ⟨(F.cen g' <| x ·), fun _ => of_mem .., ⟨x, ch, m, fun _ => rfl⟩, fun g k c mc z => ?_⟩
  choose a ma e using fun T => exists_of (mc T)
  obtain rfl := funext e
  choose e me q using fun T => exists_X (of_koszul m ma T).1 ((of_koszul m ma T).2.trans (congrFun z T))
  obtain ⟨b, f, mb, mf, rfl⟩ := ex g k a e ma me (funext q)
  refine ⟨fun T => F.of (g + #T • g') (b T), fun _ => of_mem .., funext fun T => ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, of_add (of_koszul m mb T).1 (X_mem (mf T)), of_X (mf T), add_zero, (of_koszul m mb T).2]

variable (F) in
theorem exists_span (h : g.1 ∈ Y.Convex) : ∃ n : ℕ, ∀ z ∈ F.deg H (n • Y.polar H), z ∈ Ideal.span (.range fun i => ((F.exists_params h).choose i).1) := by
  obtain ⟨c, -, k⟩ := ((d + 1) • g).2
  obtain ⟨n, l⟩ := exists_nat_ge c
  exact ⟨n, fun z m => mem_span_of_koszul (N := fun j => F.deg H (n • Y.polar H - (d + 1) • g + j • g)) (by rwa [sub_add_cancel]) <|
    (F.exists_params h).choose_spec.2.2 _ (by convert add_mem k (Y.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; change n • H.1 - _ = _; module)⟩

variable (F H)

def axes : Axes (F.deg H) d where
  h := Y.polar H
  x i := (F.exists_params (g' := Y.polar H) H.2).choose i
  mem := (F.exists_params H.2).choose_spec.1
  central _ y := (Subring.mem_center_iff.1 (Subtype.prop _) y).symm
  strong g i := by
    obtain ⟨c, k, -⟩ := g.2
    obtain ⟨m, l⟩ := exists_int_ge c
    have h : (g + m • Y.polar H).1 ∈ Y.Convex := by convert add_mem k (Y.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; change g.1 + m • H.1 = _; module
    exact (F.exists_span h).imp fun n e => Ideal.span_mono (Set.range_subset_iff.2 fun j => Set.mem_iUnion.2 ⟨m, (F.exists_params h).choose_spec.1 j⟩)
      (e _ (SetLike.pow_mem_graded n ((F.exists_params H.2).choose_spec.1 i)))

def cox : Cox (F.axes H) P where
  nef := Y.Convex.comap (Y.under H).subtype
  mem := H.2
  absorbs g := g.2.imp fun _ => And.right
  sections {g} h := ⟨fun i => .of _ ((F.exists_params (g' := g) h).choose_spec.1 i), fun _ => rfl,
    fun i => (F.exists_span (g := g) h).imp fun n e => e _ (SetLike.pow_mem_graded n ((F.axes H).mem i))⟩
  ord := (Y.under H).subtype
  injective := Subtype.val_injective
  eqn g := F.of g 1
  eqn_mem _ := of_mem ..
  central {g} _ y := (Subring.mem_center_iff.1 (F.cen g 1).2 y).symm
  eqn_zero := of_one
  eqn_add h k := by simpa using of_mul (F.one h) (F.one k) rfl
  apart {g g'} (e : g.1 ⊓ g'.1 = 0) i := by
    have big (g : Y.under H) : ∀ᶠ n : ℕ in .atTop, n • H.1 - g ∈ Y.Convex := let ⟨c, _, k⟩ := g.2
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun n l => by convert add_mem k (Y.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; module
    obtain ⟨n, u, v⟩ := ((big g).and (big g')).exists
    obtain ⟨s, m, q⟩ := exists_of (SetLike.pow_mem_graded ((d + 1) * n) ((F.axes H).mem i))
    have := F.skoda (s := s) u v
    rw [← sub_inf, e, sub_zero, sub_add_eq_add_sub, sub_add_eq_add_sub, ← succ_nsmul', smul_smul] at this
    obtain ⟨a, ma, b, mb, f, mf, rfl⟩ := this m
    set N := ((d + 1) * n) • (F.axes H).h
    have up {g : Y.under H} {a} (p : 0 ≤ g.1) (m : a ∈ F.sec ↑(N - g)) : a ∈ F.sec N ∧ F.of N a = F.of (N - g) a * F.of g 1 :=
      ⟨by simpa using F.mul m (F.one p), by simpa using of_mul m (F.one p) (sub_add_cancel N g)⟩
    obtain ⟨⟨ma, ea⟩, mb, eb⟩ := And.intro (up (le_inf_iff.1 e.ge).1 ma) (up (le_inf_iff.1 e.ge).2 mb)
    refine ⟨(d + 1) * n, ?_⟩
    rw [← q, of_add (add_mem ma mb) (X_mem mf), of_X (g := N) mf, add_zero, of_add ma mb, ea, eb]
    exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩

theorem regular : RegularFrom (F.axes H) 0 := regular_of_koszul fun n => by
  simp only [add_smul]; exact (F.exists_params (g' := Y.polar H) H.2).choose_spec.2.2 (n • Y.polar H) (nsmul_mem H.2 n)

theorem mem_nef {u : P → ℝ} : u ∈ (F.cox H).nef.map (F.cox H).ord ↔ u ∈ Y.Convex ∧ ∃ c : ℝ, Y.Dominates (c • H.1) u :=
  ⟨fun ⟨g, h, e⟩ => e ▸ ⟨h, g.2⟩, fun h => ⟨⟨u, h.2⟩, h.1, rfl⟩⟩

end Filtration
end FormsAsCovers.Tests
