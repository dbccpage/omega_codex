import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearestFlag

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Flag Lin.Sub MeasureTheory Topology
open scoped BigOperators
variable {α β I J : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {C D : GaussianFoundations.Flag α → Prop} {a b p q : GaussianFoundations.Flag α} {P : α → Prop} {w : ℝ}

structure IsProj (C : GaussianFoundations.Flag α → Prop) (y p : GaussianFoundations.Flag α) : Prop where
  mem : C p
  le {x} : C x → d2 y p ^ 2 + d2 p x ^ 2 ≤ d2 y x ^ 2

theorem IsProj.d2_le (h : IsProj C a p) (k : IsProj C b q) : d2 p q ≤ d2 a b := le_of_sq_le_sq (by
  have u := h.le k.mem; have v := k.le h.mem; have := quadrilateral a p q b
  rw [d2_comm q b, d2_comm p b, d2_comm b a] at this; rw [d2_comm q p] at v; linarith) (by simp)

theorem IsProj.unique (h : IsProj C a p) (k : IsProj C a q) : p = q := d2_eq_zero.1 (le_antisymm (by simpa using h.d2_le k) (by simp))

theorem IsProj.d2_le_d2 (h : IsProj C a p) (m : C b) : d2 a p ≤ d2 a b := le_of_sq_le_sq (by nlinarith [h.le m]) (by simp)

theorem _root_.Maass.HardSubspace₂.Copies.Nearest.isProj (h : Copies.Nearest P a p) : IsProj (·.In P) a p := ⟨h.mem, h.le⟩

theorem excess_step_le (a b : GaussianFoundations.Flag α) {s t : ℝ} (l : s < t) : exc (a t) (b s) ≤ dist a b / (t - s) := by
  refine (le_div_iff₀' (sub_pos.2 l)).2 <| Integrates.le (f := (Set.Ioc s t).indicator fun _ => exc (a t) (b s))
    ⟨continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc, by simp [l.le]⟩ (integrates_dist a b) fun u => ?_
  by_cases m : u ∈ Set.Ioc s t
  · rw [Set.indicator_of_mem m]; exact le_trans (by gcongr; exacts [m.2, m.1.le]) (excess_le_dist₂ ..)
  · simp [m]

structure IsImage (φ : α → β) : Prop where
  exc_le (X Y) : exc (φ X) (φ Y) ≤ exc X Y
  sup (X Y) : φ (X ⊔ Y) = φ X ⊔ φ Y

theorem IsImage.id : IsImage fun X : α => X := ⟨fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem IsImage.closed {φ : α → β} (h : IsImage φ) (w : ℝ) : IsClosed {p : Sq α × Sq β | ∀ t, φ (p.1.1 t) ≤ p.2.1 (t - w)} := by
  refine isClosed_of_closure_subset fun p m t => ge_of_tendsto (p.2.1.tendsto_lt _) (eventually_nhdsWithin_of_forall fun s (l : s < _) => ?_)
  obtain ⟨u, k, k'⟩ := exists_between (lt_sub_iff_add_lt.1 l)
  have := le_on_closure (f := fun _ => exc (φ (p.1.1 t)) (p.2.1 s)) (g := fun q : Sq α × Sq β => dist p.1.1 q.1.1 / (t - u) + dist q.2.1 p.2.1 / (u - w - s))
    (fun q n => by
      linarith [excess_step_le p.1.1 q.1.1 k', excess_step_le q.2.1 p.2.1 (lt_sub_iff_add_lt.2 k), h.exc_le (p.1.1 t) (q.1.1 u), excess_eq_zero₂.2 (n u),
        excess_triangle₄ (φ (p.1.1 t)) (φ (q.1.1 u)) (p.2.1 s), excess_triangle₄ (φ (q.1.1 u)) (q.2.1 (u - w)) (p.2.1 s)]) (by fun_prop) (by fun_prop) m
  exact excess_eq_zero₂.1 (le_antisymm (by simpa using this) (exc_nonneg ..))

variable [CompleteSpace α] [CompleteSpace β]

theorem IsImage.mid {φ : α → β} (h : IsImage φ) {c d : GaussianFoundations.Flag β} (u : ∀ t, φ (a t) ≤ c (t - w)) (v : ∀ t, φ (b t) ≤ d (t - w)) (t) :
    φ (mid a b t) ≤ mid c d (t - w) := by
  simp only [GaussianFoundations.Flag.mid, GaussianFoundations.Flag.smul_apply _ (inv_pos.2 (zero_lt_two' ℝ)), div_inv_eq_mul]
  refine le_glb fun x => (Monotone.of_map_sup h.sup (add_le_sup a b (a := x + w) (b := 2 * t - x - w) (by linarith))).trans ?_
  rw [h.sup]; exact sup_le_sup ((u _).trans (by simp)) ((v _).trans (by gcongr 1; linarith))

structure ClosedConvex (C : GaussianFoundations.Flag α → Prop) : Prop where
  mid {x y} : C x → C y → C (GaussianFoundations.Flag.mid x y)
  closed : IsClosed {a : Sq α | C a.1}

namespace ClosedConvex

theorem exists_proj (h : ClosedConvex C) (m : C b) (a) : ∃ p, IsProj C a p :=
  let ⟨p, m, l⟩ := Motives.Curved.Strong.exists_min (F := fun x : Sq α => dist ⟨a⟩ x ^ 2) (C := {x | C x.1}) (fun _ _ => d2_mid_sq_le ..)
    (by fun_prop) (fun _ => sq_nonneg _) (fun _ x _ y => h.mid x y) h.closed ⟨⟨b⟩, m⟩
  ⟨p.1, m, l ⟨_⟩⟩

theorem and (h : ClosedConvex C) (k : ClosedConvex D) : ClosedConvex fun a => C a ∧ D a := ⟨fun u v => ⟨h.mid u.1 v.1, k.mid u.2 v.2⟩, h.closed.inter k.closed⟩

theorem all {J : Sort*} {C : J → GaussianFoundations.Flag α → Prop} (h : ∀ j, ClosedConvex (C j)) : ClosedConvex fun a => ∀ j, C j a :=
  ⟨fun u v j => (h j).mid (u j) (v j), by convert isClosed_iInter fun j => (h j).closed; ext; simp⟩

theorem isIn (h : IsLat P) (c : IsClosed {X | P X}) : ClosedConvex (·.In P) := ⟨fun u v => u.mid v h c, (isClosed_in c).preimage Sq.continuous_val⟩

theorem le (b : GaussianFoundations.Flag α) : ClosedConvex (· ≤ b) :=
  ⟨fun {x y} u v t => by simpa using IsImage.id.mid (a := x) (b := y) (c := b) (d := b) (w := 0) (by simpa using le_def.1 u) (by simpa using le_def.1 v) t,
    by simpa [le_def] using (IsImage.id.closed 0).preimage (.prodMk_left (Sq.mk b))⟩

theorem ge (b : GaussianFoundations.Flag α) : ClosedConvex (b ≤ ·) :=
  ⟨fun {x y} u v t => by simpa using IsImage.id.mid (a := b) (b := b) (c := x) (d := y) (w := 0) (by simpa using le_def.1 u) (by simpa using le_def.1 v) t,
    by simpa [le_def] using (IsImage.id.closed 0).preimage (.prodMk_right (Sq.mk b))⟩

theorem closedConvex_lawSupportedIn (u v : ℝ) : ClosedConvex fun a : GaussianFoundations.Flag α => a.LawSupportedIn (.Icc u v) := by
  convert (ge (const u)).and (le (const v : GaussianFoundations.Flag α)) using 2 with a
  simp only [lawSupportedIn_Icc_iff, le_def, const_apply]
  refine and_congr ⟨fun e t => ?_, fun h => by simpa using h u⟩ (forall_congr' fun t => by split_ifs <;> simp_all)
  split_ifs with l; exacts [e ▸ a.antitone l, bot_le]

end ClosedConvex

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (y z : I → GaussianFoundations.Flag α)

section
local instance (priority := low) discrete : MeasurableSpace I := ⊤

def centre : GaussianFoundations.Flag α := bary (PMF.uniformOfFintype I).toMeasure y

private theorem uniform (f : I → ℝ) : ∫ i, f i ∂(PMF.uniformOfFintype I).toMeasure = 𝔼 i, f i := by
  simp [PMF.integral_eq_sum, Finset.expect_eq_sum_div_card, ← Finset.mul_sum, div_eq_inv_mul]

omit [CompleteSpace α] in
private theorem random : Random (PMF.uniformOfFintype I).toMeasure y := .of_finite

theorem centre_le (x) : 𝔼 i, d2 (y i) (centre y) ^ 2 + d2 (centre y) x ^ 2 ≤ 𝔼 i, d2 (y i) x ^ 2 := by simpa only [uniform, centre] using (random y).variance x

theorem le_pair_centre (x) : 𝔼 i, pair (y i) x ≤ pair (centre y) x := by simpa only [uniform, centre] using (random y).le_pair_bary x

theorem mean_centre : (centre y).mean = 𝔼 i, (y i).mean := by simpa only [uniform, centre] using (random y).mean_bary

theorem d2_centre_le : d2 (centre y) (centre z) ≤ 𝔼 i, d2 (y i) (z i) := by simpa only [uniform, centre] using (random y).d2_bary_le (random z)

@[simp] theorem centre_const (a : GaussianFoundations.Flag α) : centre (fun _ : I => a) = a := bary_const a

theorem centre_smul (h : 0 ≤ w) : centre (fun i => w • y i) = w • centre y := (random y).bary_smul h

theorem centre_map {f : Map α β} (e : f.IsEmb) : centre (fun i => (y i).map f) = (centre y).map f := (random y).bary_map e

variable {y}

theorem ClosedConvex.centre (h : ClosedConvex C) (m : ∀ i, C (y i)) : C (centre y) := (random y).induction (.of_forall m) (fun _ _ => h.mid) h.closed

theorem IsImage.centre {φ : α → β} (h : IsImage φ) {z : I → GaussianFoundations.Flag β} (m : ∀ i t, φ (y i t) ≤ z i (t - w)) : ∀ t, φ (centre y t) ≤ centre z (t - w) :=
  ((random y).isBary.prod (random z).isBary).mem (C := {p : WithLp 2 (Sq α × Sq β) | ∀ t, φ (p.fst.1 t) ≤ p.snd.1 (t - w)}) (fun _ u _ v => h.mid u v)
    ((h.closed w).preimage (WithLp.prod_continuous_ofLp ..)) (.of_forall m)

end

theorem centre_comp (e : J ≃ I) : centre (fun j => y (e j)) = centre y := by
  have u := centre_le y (centre fun j => y (e j))
  have v := centre_le (fun j => y (e j)) (centre y)
  have k x : 𝔼 j, d2 (y (e j)) x ^ 2 = 𝔼 i, d2 (y i) x ^ 2 := Fintype.expect_equiv e _ _ fun _ => rfl
  rw [k, k] at v; rw [d2_comm (centre y)] at u
  rw [← d2_eq_zero, ← sq_nonpos_iff]; linarith

variable {y z}

theorem centre_le_shift (h : ∀ i, y i ≤ (z i).shift w) : centre y ≤ (centre z).shift w := by
  exact le_def.2 fun t => (IsImage.id.centre (fun i t => (le_def.1 (h i) t).trans_eq (shift_apply ..)) t).trans_eq (shift_apply ..).symm

theorem centre_mono (h : ∀ i, y i ≤ z i) : centre y ≤ centre z := by simpa using centre_le_shift (y := y) (z := z) (w := 0) (by simpa)

variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

theorem isImage_map (g : Mat ι κ) : IsImage (Lin.Sub.map (L := L) g) := ⟨excess_map_le₃ g, Lin.Sub.map_sup g⟩

theorem lowers_iff {g : Mat ι κ} {a b} : Copies.Lowers (L := L) g w a b ↔ ∀ t, (a t).map g ≤ b (t - w) := forall_congr' fun _ => map_le_iff.symm

variable [Complete L]

theorem ClosedConvex.lowers (g : Mat ι ι) (w : ℝ) : ClosedConvex fun a : GaussianFoundations.Flag (L.Sub ι) => Copies.Lowers g w a a := by
  simp only [lowers_iff]; exact ⟨(isImage_map g).mid, ((isImage_map g).closed w).preimage (continuous_id.prodMk continuous_id)⟩

theorem lowers_centre {g : Mat ι κ} {y z : I → _} (h : ∀ i, Copies.Lowers (L := L) g w (y i) (z i)) : Copies.Lowers g w (centre y) (centre z) :=
  lowers_iff.2 ((isImage_map g).centre fun i => lowers_iff.1 (h i))

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
