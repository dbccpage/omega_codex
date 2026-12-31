import Gln.GaussianModel.SteinbergForms.Descent.Words.CubeRanks

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Maass Finset Descent
variable {Ω : Lin} [Tensor Ω] {J C H : Type} [DecidableEq J] [Fintype J] [DecidableEq C] [Fintype C] [DecidableEq H] [Fintype H] {s c f : Finset J}
  {δ : ℝ} {d : ℕ} {ρ : Ω.Sub Unit}
set_option linter.unusedSectionVars false

theorem excess_image_le_mul_rank {g : Ω.Map Unit Unit} {A B E Z X : Ω.Sub Unit} (a : A ≤ E ⊓ X) (b : Z ⊓ X ≤ B) (i : Indep g.graph X) (e : Indep E X) (z : Indep Z X) :
    exc (g.image A) B ≤ exc (g.image E) Z * rk X :=
  (excess_mono₃ ((g.image_mono a).trans (image_inf i e).le) b).trans_eq (isProduct_inf.excess_tensor_eq (Class.HasMap.image (P := Apart X) i e) z)

theorem delta_eq (f : Finset J → ℝ) (n : Disjoint s c) : delta f (s ∪ c) c = ∑ r ∈ c.powerset, (-1) ^ (#c - #r) * f (s ∪ r) :=
  sum_nbij' (c \ ·) (c \ ·) (by simp) (by simp) (by simp) (by simp) fun r m => by
    rw [mem_powerset] at m; rw [card_sdiff_of_subset m, Nat.sub_sub_self (card_le_card m), union_sdiff_distrib, (n.mono_right m).sdiff_eq_left]

namespace Cube
variable (X : Cube Ω J) (z : Face J C) {t u : Finset (C ⊕ H)}

def Vanishes (d : ℕ) (δ : ℝ) : Prop := ∀ ⦃s c : Finset J⦄, c ⊆ s → d < #c → X.rank s c ≤ δ
theorem indep_x (k) : Indep X.space (X.x k) := (On.indep_compl (X.on_x k) (X.off_space k)).symm

theorem obj_eq : X.obj f s c = X.obj ∅ s c * ⟨f.inf X.x, ⊥, bot_le⟩ := by
  ext : 1 <;> simp [obj, Obj.mul_rel, inf_right_comm]

section
variable {X} {Y : Diagram Ω (Finset J)} (h : ∀ s, Y.obj s = .of X.space (X.rel s))
include h

theorem restrict_obj : (Y.restrict X.x X.pos c).obj s = X.obj ∅ (s ∪ c) c := by
  have a (s) : Y.top s = X.space := congr($(h s).top); have b (s) : Y.bot s = X.space ⊓ X.rel s := congr($(h s).rel)
  ext : 1 <;> simp [obj, Diagram.obj, a, b]
  rw [(X.relationsCompatible₂ _).eq (isProduct_inf.flip.indep_finsetSup fun k _ => X.indep_x k), isProduct_inf.flip.finsetSup fun k _ => X.indep_x k]; simp only [inf_comm]

theorem restrict_rank (n : Disjoint s c) : (Y.restrict X.x X.pos c).rank s = X.rank (s ∪ c) c * (X.μ ^ #s / Y.unit) := by
  change ((Y.restrict X.x X.pos c).obj s).dim / (Y.unit * _) = _
  have := X.pos; rw [restrict_obj h, X.dim_obj (by simp) subset_union_right, card_union_of_disjoint n, card_empty]; field_simp; ring

theorem diagram_rank : Y.rank s = X.rank s ∅ * (X.μ ^ #s / Y.unit) := by simpa [Diagram.rank] using restrict_rank h (disjoint_empty_right s)

theorem regular_iff : Y.Regular X.x X.pos d δ ↔ Deltas X.rank (δ * Y.unit) ∧ X.Vanishes d (δ * Y.unit) := by
  have p (s : Finset J) := div_pos (pow_pos X.pos #s) Y.unit_pos
  have e (s : Finset J) : δ * X.μ ^ #s = δ * Y.unit * (X.μ ^ #s / Y.unit) := by rw [mul_assoc, mul_div_cancel₀ _ Y.unit_pos.ne']
  have k {s c} (n : Disjoint s c) : ∑ r ∈ c.powerset, (-1) ^ (#c - #r) * Y.rank (s ∪ r) / X.μ ^ #r = delta (X.rank · ∅) (s ∪ c) c * (X.μ ^ #s / Y.unit) := by
    rw [delta_eq _ n, sum_mul]; refine sum_congr rfl fun r m => ?_
    have := X.pos; rw [diagram_rank h, card_union_of_disjoint (n.mono_right (mem_powerset.1 m))]; field_simp; ring
  have a {P : Finset J → Finset J → Prop} : (∀ ⦃s c⦄, c ⊆ s → P s c) ↔ ∀ s c, Disjoint s c → P (s ∪ c) c :=
    ⟨fun h _ _ _ => h subset_union_right, fun h s c l => sdiff_union_of_subset l ▸ h _ _ sdiff_disjoint⟩
  refine .trans ⟨fun h => And.intro @h.1 @h.2, fun h => ⟨@h.1, @h.2⟩⟩ (and_congr (.trans ?_ a.symm) (.trans ?_ a.symm)) <;> refine forall₃_congr fun s c n => ?_
  exacts [by rw [restrict_rank h n, k n, e, ← add_mul, mul_le_mul_iff_left₀ (p s)], by rw [restrict_rank h n, e, mul_le_mul_iff_left₀ (p s)]]

end

theorem dim_cut (n : Disjoint t u) (l : u ⊆ coins C H) : ((X.mod H z).cut u t).dim = X.rank (z.corner t) (z.cuts u) * X.unit z := by rw [X.mod_cut z n l, X.dim_face z n]

theorem Face.kernels {g : Finset J → Finset J → ℝ} (h : Kernels g δ) {f : Finset (C ⊕ H) → Finset (C ⊕ H) → ℝ} {m} (p : 0 ≤ m)
    (e : ∀ t u, Disjoint t u → u ⊆ coins C H → f t u = g (z.corner t) (z.cuts u) * m) {k} (l : insert k (t ∪ u) ⊆ coins C H) (n : Disjoint t u) (a : k ∉ t)
    (b : k ∉ u) : f t (insert k u) + f (insert k t) u - f t u ≤ δ * m := by
  rw [insert_subset_iff, union_subset_iff] at l
  rw [e _ _ n l.2.2, e _ _ (disjoint_insert_left.2 ⟨b, n⟩) l.2.2, e _ _ (disjoint_insert_right.2 ⟨a, n⟩) (insert_subset l.1 l.2.2), ← add_mul, ← sub_mul]
  obtain ⟨k, -, rfl⟩ := mem_map.1 l.1
  obtain ⟨s, c, x, y, e⟩ := z.step g n a b
  exact mul_le_mul_of_nonneg_right (e.trans_le (h x y)) p

variable {X} in
theorem Vanishes.cut (h : X.Vanishes d δ) (l : t ∪ u ⊆ coins C H) (n : Disjoint t u) (a : d < #u) : ((X.mod H z).cut u t).dim ≤ δ * X.unit z := by
  rw [X.dim_cut z n (subset_union_right.trans l)]
  obtain ⟨u, -, rfl⟩ := subset_map_iff.1 (subset_union_right.trans l)
  exact mul_le_mul_of_nonneg_right (h (z.cuts_subset n) (a.trans_le (by
    rw [card_map, ← card_map z.e]; exact card_le_card (forall_mem_map.2 (by simp +contextual [Face.cuts]))))) (X.unit_pos z).le

theorem Face.notMem {k} (n : .inl k ∉ t) : z.e k ∉ t.toLeft.map z.e ∪ z.f := by simpa [n] using mt (mem_union_left _) (z.off k)
theorem Face.mem {k} (n : .inl k ∉ t) : z.e k ∈ z.corner t := by simp [corner, n]

theorem unit_eq (t : Finset (C ⊕ H)) : X.unit z = X.μ ^ #(z.corner t) * rk ((t.toLeft.map z.e ∪ z.f).inf X.x) := by
  have k (u : Finset C) := disjoint_union_right.1 (disjoint_left.2 (forall_mem_map.2 fun k (_ : k ∈ u) => z.off k))
  rw [X.rk_inf, unit, Face.corner, card_union_of_disjoint (k _).1, card_union_of_disjoint (k _).2, card_map, card_map, ← t.toLeft.card_compl_add_card]; ring

theorem acts {q : C → Ω.Map Unit Unit} (a : ∀ k, (q k).image X.space ≤ X.space) (b : ∀ k, ∀ j ≠ z.e k, Indep (q k).graph (X.x j))
    (c : ∀ k s, z.e k ∉ s → Indep (q k).graph (X.rel s)) : Acts (Sum.elim q 0) (X.mod H z) := by
  have top {k t} (n : .inl k ∉ t) : (q k).image (X.mod H z (insert (.inl k) t)).top ≤ (X.mod H z t).top := ((q k).image_mono (Mod.top_le _)).trans
    (image_inf_le (a k) (image_le (Indep.symm ((Apart _).finsetInf fun j m => (b k j (ne_of_mem_of_not_mem m (z.notMem n))).symm))))
  refine ⟨⟨Mod.top_anti _, ?_⟩, Mod.rel_anti _, ?_⟩ <;> rintro (k | k) t n
  exacts [top n, by simp, image_inf_le (top n) ((image_le ((c k _ (by simpa [Face.corner] using mt (mem_union_right _) (z.off k))).sup_right
    (Indep.symm ((Apart _).finsetSup fun j m => (b k j (ne_of_mem_of_not_mem (mem_union_right _ (z.subset m)) (z.off k))).symm)))).trans
      (sup_le_sup_right (X.mono (union_subset_union_left (by simp [erase_subset]))) _)), by simp]

def Keeps (ρ : Ω.Sub Unit) (q : J → Ω.Map Unit Unit) (δ : ℝ) : Prop := ∀ k, On (X.sites k)ᶜ ρ ∧ (q k).image X.space ≤ X.space ∧
  (∀ j ≠ k, On (X.sites j)ᶜ (q k).graph) ∧ (∀ s, k ∉ s → Indep (q k).graph (X.rel s)) ∧ ∀ s, k ∈ s →
    exc ((1 + q k).image X.space) (ρ ⊔ X.rel s) ≤ δ * X.μ ^ #s ∧ exc ((q k).image ρ) (X.rel s) ≤ δ * X.μ ^ #s

set_option maxHeartbeats 800000 in
theorem exists_flat (Ω : Lin) [Tensor Ω] {j k : J} {p : Finset J} (many : d < #p) (l : c ⊆ s \ p) (m : p ⊆ s) (n : k ∉ s) (o : j ∉ insert k s) :
    ∃ B, ∀ (X : Cube Ω J) (ρ : Ω.Sub Unit) (q : J → Ω.Map Unit Unit) δ, Kernels X.rank δ → X.Vanishes d δ → ρ ≤ X.space → X.Keeps ρ q δ →
      kernel (fun s c => exc X.space (ρ ⊔ X.rel s ⊔ c.sup X.x) / X.μ ^ #s) s c k ≤ B * |δ| := by
  suffices ∀ {ι : Type} (X : ι → Cube Ω J) (ρ : ι → Ω.Sub Unit) (q : ι → J → Ω.Map Unit Unit) (δ : ι → ℝ), (∀ i, Kernels (X i).rank (δ i) ∧ (X i).Vanishes d (δ i) ∧
      ρ i ≤ (X i).space ∧ Keeps (X i) (ρ i) (q i) (δ i)) → Small δ fun i => kernel (fun s c => exc (X i).space (ρ i ⊔ (X i).rel s ⊔ c.sup (X i).x) / (X i).μ ^ #s) s c k from
    (this (ι := {x : Cube Ω J × _ × _ × ℝ // Kernels x.1.rank x.2.2.2 ∧ x.1.Vanishes d x.2.2.2 ∧ x.2.1 ≤ x.1.space ∧ x.1.Keeps x.2.1 x.2.2.1 x.2.2.2}) (·.1.1) (·.1.2.1) (·.1.2.2.1) (·.1.2.2.2) (·.2)).imp fun _ h X ρ q δ a b c d => h.2 ⟨(X, ρ, q, δ), a, b, c, d⟩
  intro ι X ρ q δ h
  choose ker van le h using h; choose off keep far apart lift using h
  let z : Face J J := ⟨.refl _, ∅, ∅, ∅, le_rfl, by simp, by simp⟩
  let Y (i) : Cube Ω J :=
    { X i with rel := (ρ i ⊔ (X i).rel ·), mono := monotone_const.sup (X i).mono, off_rel := fun n => Class.sup _ (off i _) ((X i).off_rel n)
               relationsCompatible₂ := fun s Z h => by
                 simp only [sup_comm (ρ i), sup_right_comm _ (ρ i), ← inf_sup_assoc_of_le _ (le i)]; exact sup_le_sup_right ((X i).relationsCompatible₂ s h) _ }
  have e (i) : ((X i).mod Empty z).mod (ρ i) = (Y i).mod Empty z := Mod.ext <| funext fun t => Obj.ext rfl <| by
    have a := (X i).indep (f := t.toLeft.map z.e ∪ z.f) fun k m => Class.inf _ ((X i).off_space k) ((X i).off_rel (disjoint_left.1 (z.apart t) m))
    simp only [Mod.mod_rel, mod, obj, Obj.of_rel, Obj.of_top, Y, show z.c = ∅ from rfl, sup_empty, sup_bot_eq, inf_comm (X i).space (Finset.inf ..), inf_assoc]
    rw [sup_comm (ρ i), ← inf_sup_assoc_of_le _ (le i), a.inf_sup ((X i).indep fun k _ => off i k), inf_eq_right.2 (le i)]
  have step {i k} {t : Finset (J ⊕ Empty)} (n : .inl k ∉ t) {g : Ω.Map Unit Unit} {A E Z} (a : ∀ j ≠ k, On ((X i).sites j)ᶜ g.graph)
      (b : A ≤ E ⊓ ((X i).mod Empty z t).top) (l : g.image E ≤ (X i).space) (e : ∀ j ∉ z.corner t, On ((X i).sites j)ᶜ E ∧ On ((X i).sites j)ᶜ Z)
      (h : exc (g.image E) Z ≤ δ i * (X i).μ ^ #(z.corner t)) : exc (g.image A) (((X i).mod Empty z t).top ⊓ Z) ≤ δ i * (X i).unit z := by
    replace e (j m) := e j (disjoint_left.1 (z.apart t) m)
    refine (excess_image_le_mul_rank (Z := (X i).space ⊓ Z) (b.trans (inf_le_inf_left _ inf_le_right)) (inf_right_comm ..).le
      ((X i).indep fun j m => a j (ne_of_mem_of_not_mem m (z.notMem n))).symm ((X i).indep (e · · |>.1)).symm
      ((X i).indep fun j m => Class.inf _ ((X i).off_space j) (e j m).2).symm).trans ?_
    rw [(X i).unit_eq z t, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ((quotRank_le_of_inf_le (inf_le_inf_right _ l)).trans h) (rk_nonneg _)
  have all : coins J Empty = univ := eq_univ_of_forall (by simp [coins])
  have sp : Splits univ (fun i => δ i * (X i).unit z) (fun i => (X i).mod Empty z) (fun i => Sum.elim (q i) 0) ρ := by
    refine ⟨fun i => (X i).acts z (keep i) (fun k j n => (On.indep_compl ((X i).on_x j) (far i k j n)).symm) (apart i), ?_, ?_⟩ <;> rintro (k | ⟨⟨⟩⟩) t - n
    · simp only [e]; exact Small.of_le fun i => step n (fun j n => Class.HasMap.add .one (far i k j n)) (le_inf inf_le_left (Mod.top_le _))
        ((Lin.Map.image_add_le ..).trans (by simpa using keep i k)) (fun j n => ⟨(X i).off_space j, (Y i).off_cut (empty_subset _) n⟩)
        (by simpa [z] using (lift i k _ (z.mem n)).1)
    exact Small.of_le fun i => step n (far i k) (le_inf inf_le_right (inf_le_left.trans (Mod.top_le _))) (((q i k).image_mono (le i)).trans (keep i k))
      (fun j n => ⟨off i j, (X i).off_cut (empty_subset _) n⟩) (by simpa [z] using (lift i k _ (z.mem n)).2)
  rw [subset_sdiff] at l
  have d' : Disjoint ((insert k s)ᶜ.disjSum (∅ : Finset Empty)) (c.disjSum ∅) := by simp [disjoint_left]; rintro _ - _ n rfl; exact mt (l.1 ·) n
  refine (((sp.regular (s := ∅) (T := coins J Empty) (d := d) (j := .inl j) (J := p.disjSum ∅)
    ⟨fun _ a b c d => .of_le fun i => z.kernels (ker i) ((X i).unit_pos z).le (fun _ _ => (X i).dim_cut z) a b c d, fun _ a b c => .of_le fun i => (van i).cut z a b c⟩
    (by simp [all]) (by simp [all]) (by simpa) (by simp) (by simpa using mt (mem_insert_of_mem <| m ·) o)).step (k := .inl k) (by simpa using o)
    (by simp [all, subset_iff]; exact ⟨mt (m ·) n, fun a h => h.elim (mt (m ·) ·.2) (disjoint_left.1 l.2 ·)⟩) d' (by simp) (by simpa using mt (l.1 ·) n)).div
      (X · |>.unit_pos z)).mono fun i => ?_
  rw [le_div_iff₀ ((X i).unit_pos z), e, dim_cut _ _ d' (by simp [all]), dim_cut _ _ (disjoint_insert_right.2 ⟨by simp, d'⟩) (by simp [all]),
    dim_cut _ _ (disjoint_insert_left.2 ⟨by simpa using mt (l.1 ·) n, d'⟩) (by simp [all]), ← add_mul, ← sub_mul]
  simp only [Face.corner, Face.cuts, z, map_refl, union_empty, toLeft_insert_inl, toLeft_disjSum, compl_compl, compl_insert (s := _ᶜ), erase_insert n]; rfl

end Cube
end SteinbergForms.ModuleWords
