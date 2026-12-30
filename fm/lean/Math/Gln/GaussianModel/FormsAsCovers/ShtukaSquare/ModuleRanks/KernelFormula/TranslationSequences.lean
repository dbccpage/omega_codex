import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LabelledRingModule

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal
variable {R 𝔾 ι ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype ι] [Preorder ℒ] {B X X' : Set (ℝ × R)} {w w' t D C : ℝ} {Y : Geometry R} {s s' : R}
  {k : (consts R)ˣ}

theorem Takes.comp {a} (x : Takes Y.toSpace w s X' B) (y : Takes Y.toSpace w' s' X X') (e : w + w' = a := by linarith) : Takes Y.toSpace a (s * s') X B :=
  ⟨sec_mul x.mem y.mem, fun m => by rw [mul_smul, ← e, add_assoc]; exact x.smul (y.smul m)⟩

theorem times_unit (k : (consts R)ˣ) (t) : Y.times k.1 (Y.Γ t) = Y.Γ t := by simpa using Y.im_mul_unit 1 k t

variable (Y) in
def Like (X X' : Set (ℝ × R)) : Prop := ∃ k : (consts R)ˣ, Takes Y.toSpace 0 k.1.1 X X' ∧ ∀ t ∈ rationalSubring, Y.G (Y.Γ t) (Y.ideal X t) ≤ Y.G (Y.Γ t) (Y.ideal X' t)

def subsequenceGens (J : (ℕ → R) → R) (X : Set (ℝ × R)) : Set (ℝ × R) := (fun p => (p.1, J fun _ => p.2)) '' X

variable (Y) in
structure IsJumps (𝓙 : Filter ((ℕ → R) → R)) : Prop where
  mul (x y : ℕ → R) : ∀ᶠ J in 𝓙, J (fun m => x m * y m) = J x * J y
  mem {w : ℝ} {x : ℕ → R} : w ∈ rationalSubring → (∀ m, x m ∈ sec R w) → ∀ᶠ J in 𝓙, J x ∈ sec R w
  le {ι : Type} [Fintype ι] {x : ℕ → R} {y : ι → ℕ → R} {t : ℝ} {t' : ι → ℝ} {r : ℝ≥0∞} : t ∈ rationalSubring → (∀ i, t' i ∈ rationalSubring) →
    (∀ m, Y.G (Y.im (x m) t) (⨆ i, Y.im (y i m) (t' i)) ≤ r) → ∀ᶠ J in 𝓙, Y.G (Y.im (J x) t) (⨆ i, Y.im (J (y i)) (t' i)) ≤ r
  sub (x y : R) : ∀ᶠ J in 𝓙, J (fun _ => x - y) = J (fun _ => x) - J fun _ => y
  one : ∀ᶠ J in 𝓙, J (fun _ => 1) = 1

variable {𝓙 : Filter ((ℕ → R) → R)} [CountableInterFilter 𝓙]

theorem IsJumps.ideal (j : IsJumps Y 𝓙) (gens : IsGens B) {x : ℕ → R} {y : ι → ℕ → R} {r t'} (rt : t ∈ rationalSubring) (rt' : t' ∈ rationalSubring) (rD : D ∈ rationalSubring)
    (l : ∀ m, Y.G (Y.im (x m) t) ((⨆ i, Y.im (y i m) t') ⊔ Y.ideal B D) ≤ r) : ∀ᶠ J in 𝓙, Y.G (Y.im (J x) t) ((⨆ i, Y.im (J (y i)) t') ⊔ Y.ideal (subsequenceGens J B) D) ≤ r := by
  suffices ∀ n : ℕ, ∀ᶠ J in 𝓙, Y.G (Y.im (J x) t) ((⨆ i, Y.im (J (y i)) t') ⊔ Y.ideal (subsequenceGens J B) D) ≤ r + (n : ℝ≥0∞)⁻¹ from
    (eventually_countable_forall.2 this).mono fun _ l => (ge_of_tendsto' (ENNReal.tendsto_inv_nat_nhds_zero.const_add r) l).trans (add_zero _).le
  intro n
  obtain ⟨S, near⟩ := exists_finset_near Y.G (c := (n : ℝ≥0∞)⁻¹) (gens.ne_top (Y := Y.toSpace) (D := D)) ((Y.G.self _).trans_lt (by simp))
  refine (j.le (x := x) (r := r + (n : ℝ≥0∞)⁻¹) (y := Sum.elim y fun (p : S) _ => p.1.1.2) (t' := Sum.elim (fun _ => t') (D - ·.1.1.1)) rt
    (Sum.rec (fun _ => rt') fun p => sub_mem rD (gens.rat _ p.1.2)) fun m => ?_).mono fun J k => ?_
  · rw [iSup_sum]; exact (Y.G.triangle ..).trans (add_le_add (l m) ((Y.G.sup_sup ..).trans (by simpa using near.le)))
  · refine k.trans' (Y.G.anti_right ?_)
    simp only [iSup_sum, Sum.elim_inl, Sum.elim_inr, ideal_eq, subsequenceGens, iSup_image]
    gcongr _ ⊔ ?_
    exact iSup_le fun p => le_biSup (fun p => Y.im (J fun _ => p.2) (D - p.1)) p.1.2

theorem IsJumps.coker (j : IsJumps Y 𝓙) (gens : IsGens B) {y : ι → ℕ → R} {r} (rt : t ∈ rationalSubring) (rD : D ∈ rationalSubring) (l : ∀ m, Y.G (Y.Γ D) ((⨆ i, Y.im (y i m) t) ⊔ Y.ideal B D) ≤ r) :
    ∀ᶠ J in 𝓙, Y.G (Y.Γ D) ((⨆ i, Y.im (J (y i)) t) ⊔ Y.ideal (subsequenceGens J B) D) ≤ r := by
  filter_upwards [j.ideal gens (x := fun _ => 1) (y := y) (r := r) rD rt rD (by simpa using l), j.one] with J a b
  simpa [b] using a

variable (h : Nice 𝔾 Y C)
include h

theorem IsJumps.secs (j : IsJumps Y 𝓙) (gens : IsGens B) {x : ℕ → R} (r : w ∈ rationalSubring) (m : ∀ m, x m ∈ secs Y.toSpace B w) : ∀ᶠ J in 𝓙, J x ∈ secs Y.toSpace (subsequenceGens J B) w := by
  have rat (n : ℕ) : (1 / (n + 1) : ℝ) ∈ rationalSubring := ⟨1 / (n + 1), by simp⟩
  filter_upwards [j.mem r (m · |>.1), (eventually_countable_ball gens.count).2 fun p m => j.mem (gens.rat p m) fun _ => gens.mem p m, eventually_countable_forall.2 fun n =>
    j.ideal gens (x := x) (y := Empty.elim) (r := 0) (rat n) r (add_mem r (rat n)) fun i => (Y.G.anti_right le_sup_right).trans (le_cl.1 (Y.times_le.2 fun ξ => (m i).2 ξ)).le]
    with J a b c
  exact h.mem_idealSections_of_im_le_cl ⟨gens.count.image _, Set.forall_mem_image.2 b, Set.forall_mem_image.2 gens.rat⟩ a fun n => le_cl.2 (by simpa [iSup_of_empty] using c n)

theorem Like.units (like : Like Y X X') (x : IsGens X) (x' : IsGens X') : ∃ k : (consts R)ˣ, Takes Y.toSpace 0 k.1.1 X X' ∧ Takes Y.toSpace 0 k⁻¹.1.1 X' X := by
  obtain ⟨k, takes, le⟩ := like
  refine ⟨k, takes, .of_gens (const_mem k⁻¹.1.2) fun p m => h.mem_idealSections_of_im_le_cl x (mul_mem_sec (const_mem k⁻¹.1.2) (x'.mem p m)) fun n => ?_⟩
  replace le := le (p.1 + 1 / (n + 1)) (add_mem (x'.rat p m) ⟨1 / (n + 1), by simp⟩)
  rw [zero_add]; generalize (1 / (n + 1) : ℝ) = t at le
  have sum := Y.G.map_add_comap (Y.act k.1.1) (Y := cl Y.toSpace X (p.1 + t)) (Y' := cl Y.toSpace X' (p.1 + t)) (fun _ m => by simpa using takes.smul m) (Y.Γ (p.1 + t))
  rw [← Space.times, times_unit] at sum; simp only [G_cl] at sum
  refine le_trans (Y.times_le.2 fun ξ i => ?_) (le_cl.2 (nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left (Y.ne_top le_rfl)).1 (sum.le.trans (le.trans (add_zero _).ge)))))
  exact ⟨Y.smul_mem (const_mul_mem k⁻¹.1.2 (x'.mem p m)) i, by simpa [← mul_smul, ← mul_assoc, ← Subring.coe_mul] using (x'.secs m).2 ξ i⟩

theorem Embeds.of_iff {I : ι → Set (ℝ × R)} {p : ι → R} (src : ∀ c, IsGens (I c)) (tgt : IsGens B) (mem : ∀ c, p c ∈ sec R w)
    (iff : ∀ t ∈ rationalSubring, ∀ ξ : ι → Y.Amb, (∀ c, ξ c ∈ Y.Γ t) → (∑ c, p c • ξ c ∈ cl Y.toSpace B (w + t) ↔ ∀ c, ξ c ∈ cl Y.toSpace (I c) t)) : Embeds Y.toSpace I B w p := by
  classical
  refine ⟨src, tgt, fun c => .of_gens (mem c) fun q m => h.mem_idealSections_of_im_le_cl tgt (mul_mem_sec (mem c) ((src c).mem q m)) fun n => Y.times_le.2 fun ξ x => ?_,
    fun r m => (iff _ r _ m).1⟩
  simpa [mul_smul, add_assoc] using (iff (q.1 + 1 / (n + 1)) (add_mem ((src c).rat q m) ⟨1 / (n + 1), by simp⟩) (fun i => if i = c then q.2 • ξ else 0)
    fun _ => by split; exacts [Y.smul_mem ((src c).mem q m) x, zero_mem _]).2 fun _ => by split_ifs with e; exacts [e ▸ ((src c).secs m).2 ξ x, zero_mem _]

namespace System
variable {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {I : ∀ l, Ω l → Set (ℝ × R)} (S : System I Y.toSpace)

theorem moves_of_like {g : 𝔾} (like : ∀ l, ∃ l' ≥ l, ∃ (l'' : ℒ) (e : Ω l' ≃ Ω l''), ∀ i, Like Y (mv g (I l' i)) (I l'' (e i))) : S.Moves g := fun l => by
  classical
  obtain ⟨l', le, l'', e, like⟩ := like l
  have gens (l c) := ((S.emb l).src c).mv h.sym g
  choose k there back using fun i => (like i).units h (gens ..) ((S.emb _).src _)
  choose Z sum using fun c => S.refine c le
  have mem (c) : ∑ i ∈ Z c, S.a l'' (e i) * (k i).1.1 ∈ Formula.secs Y.toSpace S.A S.w := sum_mem fun i _ => ideal_sections_mul (S.a_mem ..) (there i).mem
  refine ⟨_, mem, .of_iff h (gens l) S.gens (mem · |>.1) fun t r ξ x => ?_⟩
  let η i := ∑ c with i ∈ Z c, ξ c
  have y (i) : η i ∈ Y.Γ t := sum_mem fun c _ => x c
  have swap (p : Ω l' → R) : ∑ c, (∑ i ∈ Z c, p i) • ξ c = ∑ i, p i • η i := by
    simp only [η, Finset.sum_smul, Finset.smul_sum]; exact Finset.sum_comm' (by simp)
  have near := sum_mem (t := .univ) fun c _ => (h.smul_mem_idealSections g S.gens (sum c)).2 _ (x c)
  simp only [smul_sub, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, swap] at near
  rw [swap, ← ((S.emb l).mv h g).iff r x]
  refine .trans ?_ ⟨fun m => (sub_mem_iff_left _ m).1 near, fun m => (sub_mem_iff_right _ m).1 near⟩
  rw [((S.emb l').mv h g).iff r y, ← e.symm.sum_comp]
  simp only [e.apply_symm_apply, mul_smul]
  rw [(S.emb l'').iff r fun _ => Y.const_smul_mem (k _).1.2 (y _), e.surjective.forall]
  simp only [e.symm_apply_apply]
  exact forall_congr' fun i => ⟨fun m => by simpa [← mul_smul, ← Subring.coe_mul] using (back i).smul m, fun m => by simpa using (there i).smul m⟩

theorem moves_of_terms [𝓙.NeBot] [Countable ℒ] (j : IsJumps Y 𝓙) {g : 𝔾} {γ : ℕ → 𝔾} (terms : ∀ f : R, ∀ᶠ J in 𝓙, J (γ · • f) = g • J fun _ => f) (moves : ∀ m, S.Moves (γ m))
    (tight : ∀ᶠ J in 𝓙, ∃ k : (consts R)ˣ, Takes Y.toSpace 0 k.1.1 (subsequenceGens J S.A) S.A ∧ Takes Y.toSpace 0 k.1.1 (subsequenceGens J S.B) S.B)
    (tight' : ∀ l c, ∀ᶠ J in 𝓙, ∃ k : (consts R)ˣ, Takes Y.toSpace 0 k.1.1 (subsequenceGens J (I l c)) (I l c)) : S.Moves g := fun l => by
  choose p mem emb using (moves · l)
  have gens := (S.emb l).src
  have sum {p : Ω l → R} (m : ∀ c, p c ∈ sec R S.w) (t) := coker_add Y.G (iSup_le fun c => Y.im_le (m c) t) (Y.ideal S.B (S.w + t))
  have coker (t) (r : t ∈ rationalSubring) := j.coker S.gens (y := fun c m => p m c) (r := Y.G (Y.Γ (S.w + t)) ((⨆ c, Y.im (p 0 c) t) ⊔ Y.ideal S.B (S.w + t))) r (add_mem S.rat r) fun m => by
    rw [← ENNReal.add_le_add_iff_right (Y.ne_top (X' := Y.ideal S.B (S.w + t)) (iSup_le fun c => Y.im_le (mem m c).1 t)), sum (mem m · |>.1), ← sum (mem 0 · |>.1)]
    simp only [(emb _).len r, h.coker_smul _ (gens _), le_rfl]
  obtain ⟨J, ⟨k, toA, toB⟩, coker, each⟩ := (tight.and <| ((eventually_countable_ball rats_countable).2 coker).and <| eventually_all.2 fun c => (tight' l c).and <|
    (j.secs h S.isGens S.rat (mem · c)).and <| ((eventually_countable_ball rats_countable).2 fun t r =>
      j.coker (gens c) (y := Empty.elim) r r fun _ => Y.G.anti_right le_sup_right).and <| (eventually_countable_ball (gens c).count).2 fun q m =>
        (j.mem ((gens c).rat q m) fun _ => (gens c).mem q m).and <| (terms q.2).and <| (j.mul (p · c) (γ · • q.2)).and <|
          j.secs h S.gens (add_mem S.rat ((gens c).rat q m)) fun i => ((emb i).takes c).secs (h.smul_mem_idealSections _ (gens c) ((gens c).secs m)) rfl).exists
  choose like inside short each using each
  have gJ (c) : IsGens (subsequenceGens J (I l c)) := ⟨(gens c).count.image _, Set.forall_mem_image.2 (each c · · |>.1), Set.forall_mem_image.2 (gens c).rat⟩
  choose κ _ back using fun c => Like.units h ((like c).imp fun _ t => ⟨t, by simpa [iSup_of_empty] using short c⟩) (gJ c) (gens c)
  have final (c) : k.1.1 * J (p · c) * (κ c)⁻¹.1.1 ∈ Formula.secs Y.toSpace S.A S.w := ideal_sections_mul (toA.secs (inside c) rfl) (back c).mem
  refine ⟨_, final, .of_len (fun c => (gens c).mv h.sym g) S.gens (fun c => ?_) fun t r => ?_⟩
  · refine (toB.comp (.of_gens (inside c).1 ?_) rfl).comp (h.sym.const g (κ c)⁻¹.1.2 ▸ (back c).mv h (gens c) (gJ c) g)
    rintro _ ⟨_, ⟨q, m, rfl⟩, rfl⟩
    obtain ⟨-, a, b, d⟩ := each c q m
    rwa [b, a] at d
  refine (ENNReal.add_le_add_iff_left (Y.ne_top le_rfl)).1 (le_trans ?_ ((sum (mem 0 · |>.1) t).trans (sum (final · |>.1) t).symm).le)
  refine add_le_add (le_trans ?_ ((Y.G.map_le (Y.act k.1.1) ..).trans (coker t r))) (by simp only [(emb _).len r, h.coker_smul _ (gens _), le_rfl])
  simp only [← Space.times.eq_1, times_unit, Y.im_mul_unit, Y.times_sup, Y.times_iSup, ← Y.times_mul]
  refine (Y.G.triangle ..).trans ((add_le_add le_rfl ((Y.G.sup_sup ..).trans ?_)).trans (add_zero _).le)
  rw [Y.G.self, zero_add, le_cl.1 (Y.times_le.2 fun _ x => by simpa using toB.smul (Y.G.le_closure _ x))]

end System
end FormsAsCovers.Blur.ModuleRanks.Formula
