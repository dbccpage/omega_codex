import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.KoszulExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TotalModuleExactness
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.StandardConditionLevels

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound RamanujanBound.Axes Grand Grand.GradedComplexes Finset Filter FormsAsCovers.Hall.Angles
open Summit.Model (block)
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] {r n : ℕ} {s t θ : ℚ}

structure Line (𝒜 : G → S) (r : ℕ) where
  deg : ℚ →+ G
  x : ℚ → Fin (r + 1) → Subring.center B
  mem {t : ℚ} : 0 < t → ∀ i, (x t i).1 ∈ 𝒜 (deg t)
  exact {t : ℚ} : 0 < t → ∀ (n : ℕ) (c : Finset (Fin (r + 1)) → B), (∀ T, c T ∈ 𝒜 (deg ((n + #T) • t))) → Koszul.d (x t) c = 0 →
    ∃ b : _ → B, (∀ T, b T ∈ 𝒜 (deg ((n + #T) • t))) ∧ Koszul.d (x t) b = c

theorem map_coef {A A' Z : Type} [CommRing A] [CommRing A'] [Ring Z] (f : A →+* Z) (g : A' →+* Z) {x : Fin n → A} {y : Fin n → A'} (h : ∀ i, f (x i) = g (y i)) (U T) :
    f (Koszul.coef x U T) = g (Koszul.coef y U T) := by simp only [Koszul.coef, map_sum, apply_ite f, apply_ite g, map_zsmul, map_zero, h]

namespace Line
variable (L : Line 𝒜 r)

abbrev part (t : ℚ) := 𝒜 (L.deg t)
instance : SetLike.GradedMonoid L.part where
  one_mem := by simpa [part] using SetLike.one_mem_graded 𝒜
  mul_mem _ _ _ _ a b := by simpa [part] using SetLike.mul_mem_graded (A := 𝒜) a b

abbrev grade := Rees.deg L.part
abbrev val : Subring.center (Rees L.part) →+* B := (Rees.val L.part).comp (Subring.subtype _)

open Classical in
def cen (t : ℚ) (x : Subring.center B) : Subring.center (Rees L.part) := if h : x.1 ∈ L.part t then ⟨Rees.of _ t x.1 h, Subring.mem_center_iff.2 fun y =>
  (Rees.central (Rees.of_mem ..) (fun a => by rw [Rees.val_of]; exact (Subring.mem_center_iff.1 x.2 a).symm) y).symm⟩ else 0

theorem cen_mem (t x) : (L.cen t x).1 ∈ L.grade t := by unfold cen; split; exacts [Rees.of_mem .., zero_mem _]
theorem val_cen {x : Subring.center B} (h : x.1 ∈ L.part t) : Rees.val _ (L.cen t x).1 = x.1 := by simp [cen, h]

theorem exact_cen (p : 0 < t) (n : ℕ) (c : Finset (Fin (r + 1)) → Rees L.part) (m : ∀ T, c T ∈ L.grade ((n + #T) • t)) (z : Koszul.d (L.cen t ∘ L.x t) c = 0) :
    ∃ b : _ → Rees L.part, (∀ T, b T ∈ L.grade ((n + #T) • t)) ∧ Koszul.d (L.cen t ∘ L.x t) b = c := by
  have k := Tests.map_koszul (Rees.val L.part).toAddMonoidHom (x := L.cen t ∘ L.x t) (y := L.x t) fun i m => (map_mul (Rees.val _) _ m).trans congr($(L.val_cen (L.mem p i)) * _)
  obtain ⟨b, mem, e⟩ := L.exact p n (Rees.val L.part ∘ c) (fun T => Rees.val_mem (F := L.part) (m T)) (funext fun T => (k c T).symm.trans (by rw [z]; exact map_zero _))
  refine ⟨fun T => Rees.of L.part _ _ (mem T), fun _ => Rees.of_mem .., funext fun T => Rees.ext (sum_mem fun i h => zsmul_mem ?_ _) (m T)
    ((k _ T).trans (by simpa [Function.comp_def] using congrFun e T))⟩
  rw [← card_erase_add_one h, ← add_assoc, succ_nsmul']; exact SetLike.mul_mem_graded (L.cen_mem ..) (Rees.of_mem ..)

structure Full (t : ℚ) (z : Fin (n + 1) → Subring.center B) : Prop where
  pos : 0 < t
  mem (i) : (z i).1 ∈ L.part t
  pow {s : ℚ} : 0 < s → ∀ y : Subring.center (Rees L.part), y.1 ∈ L.grade s → ∃ k : ℕ, y.1 ^ k ∈ Ideal.span (.range fun i => (L.cen t (z i)).1)

theorem full (p : 0 < t) : L.Full t (L.x t) := ⟨p, L.mem p, fun {s} q y m => by
  have h := (s / t).mul_den_eq_num
  obtain ⟨k, e⟩ := Int.eq_succ_of_zero_lt (Rat.num_pos.2 (div_pos q p))
  refine ⟨(r + 1) * (s / t).den, Tests.mem_span_of_koszul (N := fun j => L.grade (((r + 1) * k + j) • t)) ?_ (L.exact_cen p _)⟩
  convert SetLike.pow_mem_graded ((r + 1) * (s / t).den) m using 2
  rw [e, div_mul_eq_mul_div, div_eq_iff p.ne'] at h; simp only [nsmul_eq_mul]; push_cast at h ⊢; linear_combination -(r + 1) * h⟩

variable {L} {z z' : Fin (n + 1) → Subring.center B}

theorem Full.of_spans (p : 0 < t) (mem : ∀ i, (z i).1 ∈ L.part t) (h : ∀ᶠ s in atTop, ∀ y ∈ L.part s, ∃ c : _ → B, (∀ i, c i ∈ L.part (s - t)) ∧ ∑ i, c i * z i = y) : L.Full t z :=
  ⟨p, mem, fun {s} q y m => by
    obtain ⟨k, h⟩ := ((tendsto_id.atTop_nsmul_const q).eventually h).exists
    obtain ⟨c, mc, e⟩ := h _ (Rees.val_mem (SetLike.pow_mem_graded k m))
    refine ⟨k, Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => Rees.of L.part _ _ (mc i), Rees.ext (sum_mem fun i _ => ?_) (SetLike.pow_mem_graded k m) ?_⟩⟩
    exacts [by simpa using SetLike.mul_mem_graded (Rees.of_mem _ _ (mc i)) (L.cen_mem t (z i)), .trans (by simp [L.val_cen (mem _)]) e]⟩

theorem Full.of_nilpotent (h : L.Full t z) (mem : ∀ i, (z' i).1 ∈ L.part t) (nil : ∀ i, IsNilpotent (z i - z' i)) : L.Full t z' := ⟨h.pos, mem, fun q y m =>
  Summit.Model.pow_mem_trans (fun i y => (Subring.mem_center_iff.1 (L.cen t (z i)).2 y).symm) (fun x => (Subring.mem_center_iff.1 y.2 x).symm) (h.pow q y m) fun i => by
    obtain ⟨k, e⟩ := nil i
    have : (L.cen t (z i) - L.cen t (z' i)) ^ k = 0 := Subtype.ext (Rees.ext (SetLike.pow_mem_graded k (sub_mem (L.cen_mem ..) (L.cen_mem ..))) (zero_mem _)
      (by simpa [L.val_cen (mem _), L.val_cen (h.mem _)] using congr($e.1)))
    obtain ⟨c, e⟩ := sub_dvd_pow_sub_pow (L.cen t (z i)) (L.cen t (z i) - L.cen t (z' i)) k
    rw [this, sub_zero, sub_sub_cancel, mul_comm] at e
    exact ⟨k, Set.mem_of_eq_of_mem congr($e.1) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))⟩⟩

def Full.axes (h : L.Full t z) : Axes L.grade n := ⟨t, fun i => L.cen t (z i), fun _ => L.cen_mem .., fun _ y => (Subring.mem_center_iff.1 (Subtype.prop _) y).symm, fun g i => by
  obtain ⟨m, p, -⟩ := (existsUnique_add_zsmul_mem_Ioc h.pos g 0).exists
  exact ((L.full p).pow h.pos _ (L.cen_mem ..)).imp fun _ k => Ideal.span_mono (Set.range_subset_iff.2 fun _ => Set.mem_iUnion.2 ⟨m, L.cen_mem ..⟩) k⟩

abbrev Full.coords (h : L.Full t z) : Coords L.grade (.nonneg ℚ) n := ⟨t, L.cen t ∘ z, h.pos.le, fun _ => L.cen_mem ..⟩

theorem Full.noZero (h : L.Full t z) {m} {y : Fin (m + 1) → _} (k : L.Full s y) : h.coords.NoZero k.axes := fun _ => h.pow k.pos _ (L.cen_mem ..)

variable (L)
abbrev axes := (L.full one_pos).axes

abbrev levels : Ordinary.Levels L.axes := ⟨.id ℚ, rfl, 1, fun n l => Tests.regular_of_koszul (𝔸 := L.axes) (L.exact_cen one_pos) n (by omega),
  fun _ p => ⟨(L.full p).axes, rfl, (L.full p).noZero _, (L.full one_pos).noZero _,
  fun n l => Tests.regular_of_koszul (𝔸 := (L.full p).axes) (L.exact_cen p) n (by omega)⟩⟩

variable (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G)

abbrev mod : GrMod L.grade (ModuleCat.{0} R) := (M.twist a).restrict L.deg (Rees.val L.part) fun _ _ => Rees.val_mem

def Good (t : ℚ) : Prop := ∀ s ≥ t, L.axes.Good (L.mod M a) s

variable {L M a} {C : AddSubmonoid G}

theorem mod_act {x} (m : x ∈ L.grade θ) (e : s + θ = t) : (L.mod M a).act s t x = M.act (L.deg s + a) (L.deg t + a) (Rees.val _ x) :=
  GrMod.restrict_act _ _ _ _ (by rwa [← e, add_sub_cancel_left])

theorem Full.exactAt_iff {z : Coords 𝒜 C n} (h : L.Full θ z.x) (e : z.h = L.deg θ) : h.coords.ExactAt (L.mod M a) t ↔ z.ExactAt M (L.deg t + a) := by
  have : h.coords.kos (L.mod M a) t = block M (fun T => L.deg (t + #T • θ) + a) (fun T => L.deg (t + #T • θ) + a) fun U T => (Koszul.coef z.x U T).1 :=
    LinearMap.ext fun v => funext fun U => by
      rw [Model.block_apply, Model.block_apply M]
      refine Fintype.sum_congr _ _ fun T => ?_
      rw [mod_act (coef_mem (z := h.coords) (g := (t + #· • θ)) (t := t) (fun _ => rfl) U T) (add_sub_cancel ..)]
      congr 3
      exact map_coef L.val (Subring.center B).subtype (fun i => L.val_cen (h.mem i)) U T
  rw [Coords.ExactAt, this]
  exact (congrArg (fun a => letI d := block M a a fun U T => (Koszul.coef z.x U T).1; Function.Exact d d) (funext fun T => by rw [map_add, map_nsmul, e, add_right_comm])).to_iff

theorem Good.from (g : L.Good M a t) (h : L.Full θ z) : h.coords.From (L.mod M a) t := fun _ m =>
  Whole.exact_of_noZero (Δ := .Ici t) h.coords.mem (h.noZero (L.full one_pos))
    (fun _ l n => ⟨le_add_of_le_of_nonneg l (nsmul_nonneg h.pos.le _), Set.mem_Ici.2 (le_add_of_le_of_nonneg l (nsmul_nonneg (zero_le_one' ℚ) n))⟩) g
    (Set.mem_Ici.2 (sub_nonneg.1 (AddSubmonoid.mem_nonneg.1 m)))

variable (pos : ∀ t ≥ 0, L.deg t ∈ C)

abbrev Full.big (h : L.Full t z) : Coords 𝒜 C n := ⟨L.deg t, z, pos _ h.pos.le, h.mem⟩

theorem good_of_from {b} (h : ((L.full one_pos).big pos).From M b) (m : L.deg t + a - b ∈ C) : L.Good M a t := fun s l => by
  simpa using (Model.good_iff_exact (𝔸 := L.axes) (M := L.mod M a) (g := s)).2 (fun n => (Full.exactAt_iff (z := (L.full one_pos).big pos) (t := s + n • 1) (L.full one_pos) rfl).2
    (h (by convert add_mem m (pos (s + n • 1 - t) (by simp; linarith [n.cast_nonneg (α := ℚ)])) using 1; rw [map_sub]; abel))) 0

theorem Full.from (k : L.Full t z) (h : ((L.full one_pos).big pos).From M a) : (k.big pos).From M a := fun b m => by
  simpa using (Full.exactAt_iff (z := k.big pos) (a := b) (t := 0) k rfl).1 ((good_of_from (t := 0) pos h (by simpa)).from k (by simp))

end Line
end FormsAsCovers.Summit.Products.Spans
