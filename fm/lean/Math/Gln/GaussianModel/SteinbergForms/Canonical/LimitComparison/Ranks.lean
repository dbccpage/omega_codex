import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.FarNumber

noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations RankTwoForms Filling Filter Topology Finset Lifting Asymptotics
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg volume)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {ι Λ : Type} [Fintype ι] {D E J : Filling.Divisor n} {m : Fin 2 → ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {A : ι → Y.Pt → K.Sub Unit} {ε : ℝ} {u b : Y.Pt → Bop K} {p : ι → Y.Pt → Bop K}

theorem _root_.SteinbergForms.Filling.Fibre.Splitting.cutsOut (h : Y.Splitting A D ε u p) (z : 0 ≤ ε) (o : Off Y.sites u) (t) :
    Y.CutsOut (fun y => univ.sup (A · y)) ((Fintype.card ι + 1) * ε) u (pw t * (u - ∑ o, p o)) := by
  refine ⟨h.narrow.mono (le_mul_of_one_le_left z (by simp)), o, le_trans ?_ ((add_le_add h.fixes (sum_le_sum (s := univ) fun o _ => h.into o)).trans (by simp; linarith))⟩
  rw [← Weight.map_sum, ← Weight.map_add]
  refine Weight.mono _ fun y => ?_
  have ker (a : Bop K) : (Bop.val ((Bop.power K t).1 * a)).ker = (Bop.val a).ker := by ext; simp [map_eq_zero_iff _ (ValuedField.scalarMap_bijective t).1]
  simp only [dist_eq_excess_add_excess, Pi.mul_apply, ker, Pi.sub_apply, Finset.sum_apply]
  refine add_le_add le_rfl ((excess_mono₃ (fun z k => ?_) le_rfl).trans ((Lin.Map.excess_preimage_le₄ ..).trans (exc_finsetSup_le_sum ..)))
  have : Bop.val (u y) z = ∑ o, Bop.val (p o y) z := by simpa [sub_eq_zero] using k
  exact Lin.Map.mem_preimage.2 (this ▸ sum_mem fun o m => le_sup (f := fun o => (Bop.val (p o y)).range) m (Lin.Map.mem_image.2 ⟨z, by simp, rfl⟩))

theorem _root_.SteinbergForms.Filling.Fibre.Splitting.moved (h : Y.Splitting A D ε u p) {g : Equiv.Perm Site} (fix : ∀ o y, perm g (A o y) = A o y) : Y.Splitting A D ε (g • u) (g • p ·) := by
  refine ⟨h.narrow.perm g, fun o => Y.perm_mem g (h.mem o), fun o => (Weight.mono _ fun y => ?_).trans (h.into o), (Weight.mono _ fun y => ?_).trans h.fixes⟩
  · rw [← (perm g).excess_hom_eq (Bop.val (p o y)).range, fix]; simp [Bop.val_perm]
  rw [← (perm g).excess_hom_eq ((Bop.val (u y)).preimage _), show (g • u) y - ∑ o, (g • p o) y = g • (u y - ∑ o, p o y) by simp [smul_sub, smul_sum]]
  generalize u y - _ = b
  simp [Bop.val_perm, fix, Function.comp_def]

theorem _root_.SteinbergForms.Filling.Fibre.Splitting.total [Nonempty ι] (h : Y.Splitting A D ε u p) : Y.Splitting (fun _ y => univ.sup (A · y)) D ε u p :=
  ⟨h.narrow, h.mem, fun o => (Weight.mono _ fun y => excess_mono₃ le_rfl (le_sup (f := (A · y)) (mem_univ o))).trans (h.into o), by simpa only [sup_const univ_nonempty] using h.fixes⟩

theorem corner_le (z : 0 ≤ m) (l : ε ≤ 2) (e : std n (m + 2) ≤ E) : ε • std n 1 ≤ E ∧ .corner m 0 + ε • std n 1 ≤ E := by
  have : std n m + ε • std n 1 ≤ E := by grw [Divisor.smul_std_le l, ← e, ← map_smul, ← map_add]; exact le_of_eq (congrArg _ (by ext; simp))
  exact ⟨(le_add_of_nonneg_left (Divisor.std_nonneg z)).trans this, (add_le_add (Divisor.std_apply m).ge le_rfl).trans this⟩

variable (Y D m ε) in
def images (p : (Fin 2 → Fin n) → ι → Y.Pt → Bop K) : K.Sub (Fin (Y.dim D)) := univ.sup fun c : _ × ι => (Y.act (D - .corner m c.1 - ε • std n 1) D (p c.1 c.2)).range

end

variable {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {l : Filter Λ} {Y : ∀ j, Fibre n (K j)} {A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit} {ε : Λ → ℝ}
  {u : ∀ j, (Fin 2 → Fin n) → (Y j).Pt → Bop (K j)} {p : ∀ j, (Fin 2 → Fin n) → ι → (Y j).Pt → Bop (K j)} {M B : ∀ j, (K j).Sub (Fin ((Y j).dim J))}

variable (l Y A m ε u p) in
structure Splitters : Prop where
  nonneg : 0 ≤ m
  tendsto : Tendsto ε l (𝓝 0)
  small (j) : ε j ∈ Set.Ioc 0 2
  splitting (j c) : (Y j).Splitting (A j) (.corner m c) (ε j) (u j c) (p j c)
  off (j c) : Off (Y j).sites (u j c) ∧ ∀ o, Off (Y j).sites (p j c o)

namespace Splitters
variable (h : Splitters m l Y A ε u p)
include h

theorem denominators (c) : Denominators l ε (u · c) := ⟨h.tendsto, (h.small · |>.1.le), (h.splitting · c |>.narrow), (h.off · c |>.1)⟩

theorem mem (c o j) : p j c o ∈ (Y j).ringOff (Y j).sites := ⟨⟨_, (h.splitting j c).mem o⟩, (h.off j c).2 o⟩

theorem acts (j c o) : (Y j).Acts (D - .corner m c - ε j • std n 1) D (p j c o) := .of_mem ((h.splitting j c).mem o) ((h.off j c).2 o)

theorem presents (e : std n (m + 2) ≤ E - D) (t : Λ → ℝ) : Presents l Y (total A) D E fun j => pw (t j) * (u j 0 - ∑ o, p j 0 o) :=
  ⟨fun j => have le := corner_le h.nonneg (h.small j).2 e; Frames.Acts.acts_power_mul ⟨sub_mem ((Y j).forms_mono le.1 (h.splitting j 0).narrow.mem)
      (sum_mem fun o _ => (Y j).forms_mono le.2 ((h.splitting j 0).mem o)), (h.off j 0).1.sub (.sum fun o _ => (h.off j 0).2 o)⟩ _,
    fun j => (Fintype.card ι + 1) * ε j, (u · 0), by simpa using h.tendsto.const_mul _,
    fun j => ⟨mul_pos (by positivity) (h.small j).1, (h.splitting j 0).cutsOut (h.small j).1.le (h.off j 0).1 _⟩⟩

theorem inside (f : Follows l (total A) M) (c o) (F : Λ → _) : Below l (fun j => (Y j).unit) (img (ops J (p · c o)) fun j => secs (F j) J (Y j)) M :=
  ((Below.of_le fun j => (Y j).gauss.range_le ..).image _).trans (Follows.below (.trans (.of_mean h.tendsto fun j => (h.splitting j c).into o)
    (.of_le fun j y => le_sup (f := (A j · y)) (mem_univ o))) (Follows.top.image (h.mem c o)) f)

theorem fixes (f : Follows l (total A) M) {c g} (inv : Inverts l (u · c) g) : Below l (fun j => (Y j).unit) (img (1 - ∑ o, ops J (p · c o) * g) M) ⊥ := by
  have den := h.denominators c
  let b (j) := u j c - ∑ o, p j c o
  have op : ops J b = ops J (u · c) - ∑ o, ops J (p · c o) := funext fun j => by
    have := map_sub (FilledFibreForms.Rep.jets (Y j).gauss J).op ⟨_, den.mem j⟩ (∑ o, ⟨_, h.mem c o j⟩)
    rw [map_sum] at this
    simpa [FilledFibreForms.Rep.op] using! this
  have a : Below l (fun j => (Y j).unit) M (img (ops J (u · c)) (pre b ⊥)) := Follows.below
    ((den.onto _).trans (.image (.of_mean h.tendsto fun j => by simpa [b, total] using! (h.splitting j c).fixes) _)) f
    ((Follows.bot.preimage (a := b) fun j => sub_mem (den.mem j) (sum_mem fun o _ => h.mem c o j)).image den.mem)
  refine (a.image _).trans ?_
  rw [← img_mul, show (1 - ∑ o, ops J (p · c o) * g) * ops J (u · c) = ops J b + (∑ o, ops J (p · c o)) * (1 - g * ops J (u · c)) by rw [op, ← sum_mul]; noncomm_ring]
  refine .image_add (.of_le fun j => Lin.Map.image_le_iff.2 inf_le_right) ?_
  rw [img_mul]
  exact ((((Below.of_le fun _ => inf_le_left).image _).trans inv.out).image _).mono le_rfl fun j => (Lin.Map.image_bot _).le

theorem generates (f : Follows l (total A) M) (all : ∀ c o, (img (ops J (p · c o)) fun j => secs (D - .corner m c - ε j • std n 1) J (Y j)) ≤ B) (big : n ^ 3 • m ≤ deg D)
    (wide : deg D + n • m ≤ deg J) : Below l (fun j => (Y j).unit) (M ⊓ fun j => secs D J (Y j)) B := by
  choose g inv using fun c => (h.denominators c).exists_inverts J
  have fix (c) {X} (le : X ≤ M) := ((Below.of_le le).image _).trans (h.fixes f (inv c))
  have a (c o) {F} (le : F ≤ D) := (img_mul (ops J (p · c o)) (g c) fun j => secs F J (Y j)).symm ▸ ((inv c).below (fun j => (Y j).gauss.range_le ..) ((h.denominators c).sections_le_image_narrower
    ((Divisor.deg_le le).trans ((le_add_of_nonneg_right (nsmul_nonneg h.nonneg _)).trans wide)))).image (ops J (p · c o))
  have P := projects (D := D) h.nonneg wide (fun c => h.fixes f (inv c)) fun c F le => .image_sum fun o => (a c o le).trans
    ((h.inside f c o _).le_inf (.of_le fun j => image_sections₂ (.of_mem ((h.splitting j c).mem o) ((h.off j c).2 o))))
  refine (Projects.generates (B := M ⊓ B) { P with
    fixes := fun i => fix i inf_le_left
    into := fun i => (P.into i).le_inf (.image_sum fun o => (a i o (sub_le_self _ (map_zero (walls (n := n)) ▸ walls_mono
      (Set.indicator_nonneg fun _ _ => h.nonneg _)))).mono le_rfl (by rw [walls_chart]; exact all i o)) }
    (fun i => fix i inf_le_left) (inf_le_right.trans fun j => ?_)).mono le_rfl inf_le_right
  rw [Finset.sup_apply]
  exact frameSections_le_sup_charts _ (nsmul_nonneg (fun _ => h.nonneg _) _) fun k => le_of_eq_of_le (by simp [deg_walls]; ring) (big k)

theorem rank_add (e : std n (m + 2) ≤ E - D) (big : n ^ 3 • m ≤ deg D) (t : Λ → ℝ) : (fun j =>
    rk ((Y j).act D E (pw (t j) * (u j 0 - ∑ o, p j 0 o))).range + rk (images D m (Y j) (ε j) (p j)) - (Y j).unit * volume D) =o[l] fun j => (Y j).unit := by
  have inside {j D E a} (h : (Y j).Acts D E a) : ((Y j).act D E a).range ≤ (Y j).frame E := h.image_le ⊤
  have pres := h.presents e t
  have den := h.denominators 0
  obtain ⟨J, wide, lD, lE⟩ : ∃ J : Filling.Divisor n, deg D + n • m ≤ deg J ∧ deg D ≤ deg J ∧ deg E ≤ deg J := ⟨std n ((deg D + n • m) ⊔ (deg D ⊔ deg E)), by
    rw [Divisor.deg_std]; exact ⟨le_sup_left, sup_le_iff.1 le_sup_right⟩⟩
  have f := Denominators.follows (E := J) (l := l) ⟨by simpa using h.tendsto.const_mul (Fintype.card ι + 1 : ℝ), fun j => mul_nonneg (by positivity) (den.nonneg j),
    fun j => ((h.splitting j 0).cutsOut (den.nonneg j) (den.off j) 0).narrow, den.off⟩
    (fun j => (h.splitting j 0).cutsOut (den.nonneg j) (den.off j) (t j)) fun j => ⟨⟨_, (pres.acts j).mem⟩, (pres.acts j).off⟩
  obtain ⟨b, eq⟩ : ∃ b : ∀ j, (Y j).Pt → Bop (K j), ∀ j, pw (t j) * (u j 0 - ∑ o, p j 0 o) = b j := ⟨_, fun _ => rfl⟩
  simp only [eq] at pres f ⊢
  let S := univ.sup fun c : _ × ι => img (ops J (p · c.1 c.2)) fun j => secs (D - .corner m c.1 - ε j • std n 1) J (Y j)
  let N := pre (E := J) b ⊥ ⊓ fun j => secs D J (Y j)
  have lo : Below l (fun j => (Y j).unit) (img (ops J (u · 0)) N) S := by
    refine .trans ?_ (h.generates f (fun c o => le_sup_of_le (mem_univ (c, o)) le_rfl) big wide)
    exact ((Below.of_le inf_le_left).image _).le_inf (((Below.of_le inf_le_right).image _).trans (den.image_sections₂ fun k => by
      have := Divisor.deg_le e k; have := lE k; have := h.nonneg k; simp at *; linarith))
  have hi : Below l (fun j => (Y j).unit) S (img (ops J (u · 0)) N) := by
    obtain ⟨g, inv⟩ := den.exists_inverts J
    have a : Below l _ S _ := .finsetSup_le fun c _ => h.inside f c.1 c.2 _
    have b : Below l _ S _ := (den.sections_le_image_narrower lD).mono (Finset.sup_le fun c _ j => image_sections₂ (h.acts j c.1 c.2)) le_rfl
    have c := ((inv.below (fun _ => inf_le_left) a).le_inf ((inv.below (fun j => (Y j).gauss.range_le ..) b).mono le_rfl (Y' := fun j => secs D J (Y j))
      fun j => sections_mono₃ _ (by simpa using Divisor.smul_std_le (n := n) (den.nonneg j)))).image (ops J (u · 0))
    have d := a.image (1 - ops J (u · 0) * g)
    rw [← img_mul, show (1 - ops J (u · 0) * g) * ops J (u · 0) = ops J (u · 0) * (1 - g * ops J (u · 0)) by noncomm_ring, img_mul] at d
    replace d := d.trans ((((Below.of_le fun _ => inf_le_left).image _).trans inv.out).image _)
    rw [← img_mul] at c
    exact ((d.mono le_rfl fun j => (Lin.Map.image_bot _).trans_le bot_le).image_add c).mono (fun j => by simp [img]) le_rfl
  refine IsBigO.trans_isLittleO (.of_norm_le fun j => ?_) ((IsLittleO.add lo hi).add (den.ker (E := J)))
  have a : rk (S j) = rk (images D m (Y j) (ε j) (p j)) := by
    rw [← rk_jet _ lD (X := images ..) (Finset.sup_le fun c _ => inside (h.acts j c.1 c.2)), images, Sections.image_finsetSup]
    simp only [S, Finset.sup_apply, jet_range (h.acts ..), img]
  have c := Lifting.rk_image_add (ops J b j) (secs D J (Y j))
  rw [← jet_range (pres.acts j), rk_jet _ lE (inside (pres.acts j)), rk_frameSections _ lD, show secs D J (Y j) ⊓ (ops J b j).ker = N j from
    le_antisymm (le_inf (inf_le_inf_right _ ((Y j).gauss.range_le ..)) inf_le_left) fun _ h => ⟨h.2, h.1.2⟩] at c
  have d := Lifting.rk_image_add (ops J (u · 0) j) (N j)
  have k : rk (N j ⊓ (ops J (u · 0) j).ker) ≤ rk (pre (E := J) (u · 0) ⊥ j) := rk_mono fun _ h => ⟨h.1.1.1, h.2⟩
  have r := abs_le.1 (abs_rk_sub_le (img (ops J (u · 0)) N j) (S j))
  rw [Real.norm_eq_abs, abs_le, Pi.bot_apply, excess_bot₂]; rw [dist_eq_excess_add_excess] at r; unfold img at r ⊢
  constructor <;> linarith [rk_nonneg (N j ⊓ (ops J (u · 0) j).ker)]

end Splitters
end SteinbergForms.Sections
