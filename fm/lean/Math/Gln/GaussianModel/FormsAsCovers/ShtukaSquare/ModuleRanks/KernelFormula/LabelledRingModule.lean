import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Division

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal
variable {R 𝔾 ι ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype ι] [Preorder ℒ] {B X : Set (ℝ × R)} {w t C : ℝ} {u : R}

section
variable (Y : Space R) {I : ι → Set (ℝ × R)} {p : ι → R}

def dot (p : ι → R) : (ι → Y.Amb) →ₗ[Y.Λ] Y.Amb := ∑ c, Y.act (p c) ∘ₗ .proj c

structure Embeds (I : ι → Set (ℝ × R)) (B : Set (ℝ × R)) (w : ℝ) (p : ι → R) : Prop where
  src (c : ι) : IsGens (I c)
  tgt : IsGens B
  takes (c : ι) : Takes Y w (p c) (I c) B
  inj {t : ℝ} {ξ : ι → Y.Amb} : t ∈ rationalSubring → (∀ c, ξ c ∈ Y.Γ t) → ∑ c, p c • ξ c ∈ cl Y B (w + t) → ∀ c, ξ c ∈ cl Y (I c) t

variable {Y}

@[simp] theorem dot_apply (ξ) : dot Y p ξ = ∑ c, p c • ξ c := by simp [dot]

theorem map_dot : (Submodule.pi .univ fun _ => Y.Γ t).map (dot Y p) = ⨆ c, Y.im (p c) t := by
  classical
  rw [← iSup_map_single, Submodule.map_iSup]
  exact iSup_congr fun c => by rw [← map_comp]; exact congrArg (Submodule.map · (Y.Γ t)) (LinearMap.ext fun ξ => by simp [Pi.single_apply])

theorem dot_add (h : ∀ c, Takes Y w (p c) (I c) B) (t) : Y.G (⨆ c, Y.im (p c) t) (Y.ideal B (w + t)) +
    Y.G ((Submodule.pi .univ fun _ => Y.Γ t) ⊓ (cl Y B (w + t)).comap (dot Y p)) (.pi .univ fun c => cl Y (I c) t) = ∑ c, Y.G (Y.Γ t) (Y.ideal (I c) t) := by
  rw [← map_dot, ← G_cl, Y.G.map_add_comap _ fun ξ m => by simpa using sum_mem fun c _ => (h c).smul (m c trivial)]; simp

namespace Embeds

theorem len (h : Embeds Y I B w p) (r : t ∈ rationalSubring) : Y.G (⨆ c, Y.im (p c) t) (Y.ideal B (w + t)) = ∑ c, Y.G (Y.Γ t) (Y.ideal (I c) t) := by
  rw [← dot_add h.takes, Y.G.eq_zero (X := (Submodule.pi .univ fun _ => Y.Γ t) ⊓ (cl Y B (w + t)).comap (dot Y p))
    (Y := .pi .univ fun c => cl Y (I c) t) fun ξ m c _ => h.inj r (m.1 · trivial) (by simpa using m.2) c, add_zero]

theorem of_len (src : ∀ c, IsGens (I c)) (tgt : IsGens B) (h : ∀ c, Takes Y w (p c) (I c) B)
    (l : ∀ t ∈ rationalSubring, ∑ c, Y.G (Y.Γ t) (Y.ideal (I c) t) ≤ Y.G (⨆ c, Y.im (p c) t) (Y.ideal B (w + t))) : Embeds Y I B w p := ⟨src, tgt, h, fun {t ξ} r m k c => by
  have := nonpos_iff_eq_zero.1 <| (ENNReal.add_le_add_iff_left (Y.ne_top (iSup_le fun c => Y.im_le (h c).mem t))).1 <|
    (dot_add h t).le.trans ((l t r).trans (add_zero _).ge)
  refine (Y.G.closed_closure (Y.ideal (I c) t)).comap (LinearMap.proj (φ := fun _ : ι => Y.Amb) c) (Y.G.zero_trans this (Y.G.eq_zero fun _ m => m c trivial)) (x := ξ) ⟨fun c _ => m c, by simpa⟩⟩

theorem iff (h : Embeds Y I B w p) {ξ : ι → Y.Amb} (r : t ∈ rationalSubring) (m : ∀ c, ξ c ∈ Y.Γ t) : ∑ c, p c • ξ c ∈ cl Y B (w + t) ↔ ∀ c, ξ c ∈ cl Y (I c) t :=
  ⟨h.inj r m, fun k => sum_mem fun c _ => (h.takes c).smul (k c)⟩

end Embeds

variable {Y : Geometry R} (h : Nice 𝔾 Y C)
include h

theorem Takes.mv (k : Takes Y.toSpace w u X B) (x : IsGens X) (b : IsGens B) (g : 𝔾) : Takes Y.toSpace w (g • u) (mv g X) (mv g B) :=
  .of_gens (h.sym.sec g k.mem) (Set.forall_mem_image.2 fun q m => smul_mul' g u q.2 ▸ h.smul_mem_idealSections g b (k.secs (x.secs m) rfl))

theorem Embeds.mv (k : Embeds Y.toSpace I B w p) (g : 𝔾) : Embeds Y.toSpace (mv g <| I ·) (mv g B) w (g • p ·) :=
  .of_len (fun c => (k.src c).mv h.sym g) (k.tgt.mv h.sym g) (fun c => (k.takes c).mv h (k.src c) k.tgt g) fun t r => by
    simp only [h.excess_smul_ideal g k.tgt fun c => (k.takes c).mem, k.len r, h.coker_smul g (k.src _), le_rfl]

end

variable {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {I : ∀ l, Ω l → Set (ℝ × R)}

variable (I) in
structure System (Y : Space R) where
  w : ℝ
  B : Set (ℝ × R)
  θ : R
  a (l : ℒ) : Ω l → R
  rat : w ∈ rationalSubring
  gens : IsGens B
  emb (l : ℒ) : Embeds Y (I l) B w (a l)
  sum (l : ℒ) : θ - ∑ c, a l c ∈ secs Y B w
  refine {l l' : ℒ} (c : Ω l) : l ≤ l' → ∃ Z : Finset (Ω l'), a l c - ∑ i ∈ Z, a l' i ∈ secs Y B w

namespace System
variable {Y : Geometry R} (S : System I Y.toSpace)

def A : Set (ℝ × R) := (Set.range fun p : Σ l, Ω l => (S.w, S.a p.1 p.2)) ∪ S.B

def Moves (g : 𝔾) : Prop := ∀ l, ∃ p, (∀ c, p c ∈ secs Y.toSpace S.A S.w) ∧ Embeds Y.toSpace (mv g <| I l ·) S.B S.w p

theorem a_mem (l c) : S.a l c ∈ secs Y.toSpace S.A S.w := mem_ideal_sections (.inl ⟨⟨l, c⟩, rfl⟩) ((S.emb l).takes c).mem

theorem isGens [Countable ℒ] : IsGens S.A := (IsGens.range (fun _ => (S.a_mem ..).1) fun _ => S.rat).union S.gens

variable {S} (h : Nice 𝔾 Y C)
include h

theorem decompose (m : u ∈ secs Y.toSpace S.A S.w) {δ : ℝ} (p : 0 < δ) : ∃ τ ∈ sec R δ, 1 - δ ≤ ‖τ‖ ∧
    ∀ᶠ l in atTop, ∃ b : Ω l → R, (∀ c, b c ∈ sec R δ) ∧ u * τ - ∑ c, S.a l c * b c ∈ secs Y.toSpace S.B (S.w + δ) := by
  classical
  refine h.near m p ⟨⟨{y | ∀ᶠ l in atTop, ∃ b : Ω l → R, (∀ c, b c ∈ sec R δ) ∧ y - ∑ c, S.a l c * b c ∈ secs Y.toSpace S.B (S.w + δ)}, fun x y => ?_⟩,
    .of_forall fun _ => ⟨0, by simp⟩⟩ ?_
  · exact (Eventually.and x y).mono fun l ⟨⟨b, x, i⟩, b', y, j⟩ => ⟨b + b', fun c => add_mem (x c) (y c), by
      simpa only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_mem i j⟩
  rintro q (⟨⟨l, c⟩, rfl⟩ | m) b k
  · rw [add_sub_cancel_left] at k
    refine (eventually_ge_atTop l).mono fun l' le => ?_
    obtain ⟨Z, m⟩ := S.refine c le
    exact ⟨fun i => if i ∈ Z then b else 0, fun _ => by dsimp; split <;> simp [k], by simpa [sub_mul, Finset.sum_mul] using ideal_sections_mul m k rfl⟩
  · exact .of_forall fun _ => ⟨0, by simpa using ideal_sections_mul (w' := S.w + δ) (S.gens.secs m) k⟩

theorem Moves.partner [Countable ℒ] [IsDirectedOrder ℒ] [Nonempty ℒ] {g : 𝔾} (moves : S.Moves g) (m : u ∈ secs Y.toSpace S.A S.w) (gens : IsGens X)
    (takes : Takes Y.toSpace S.w u X S.B) (r : t ∈ rationalSubring) : ∃ u' ∈ secs Y.toSpace S.A S.w, Takes Y.toSpace S.w u' (mv g X) S.B ∧
      Y.G (Y.Γ (S.w + t)) (Y.im u' t ⊔ Y.ideal S.B (S.w + t)) ≤ Y.G (Y.Γ (S.w + t)) (Y.im u t ⊔ Y.ideal S.B (S.w + t)) := by
  choose τ mem rank late using fun n : ℕ => decompose h m (Nat.one_div_pos_of_nat (n := n))
  choose l b sb null using fun n => (late n).exists
  choose p inside emb using moves
  obtain ⟨z, full⟩ := h.exists_inverse (fun n => h.sym.sec g (mem n)) fun n => (rank n).trans (Bezout.rkOf_hom (MulSemiringAction.toRingHom 𝔾 R g) _).ge
  let y n := ∑ c, p (l n) c * g • b n c
  have my (n) : y n ∈ secs Y.toSpace S.A _ := sum_mem fun c _ => ideal_sections_mul (inside _ c) (h.sym.sec g (sb n c)) rfl
  have key {t n ξ} (r : t ∈ rationalSubring) (k : ξ ∈ back Y.toSpace (g • τ ·) z t n) :
      (y n * z n) • ξ ∈ cl Y.toSpace S.B (S.w + t) ↔ (g • u) • ξ ∈ cl Y.toSpace (mv g S.B) (S.w + t) := by
    rw [mem_back] at k
    have x (c) : (g • b n c) • z n • ξ ∈ Y.Γ t := sec_smul (h.sym.sec g (sb n c)) k.1
    have := idealSections_smul (D := S.w + t) (h.smul_mem_idealSections g S.gens (null n)) k.1
    simp only [y, smul_sub, Finset.smul_sum, smul_mul', sub_smul, mul_smul, Finset.sum_smul, k.2] at this ⊢
    rw [(emb _).iff r x, ← ((S.emb _).mv h g).iff r x]
    exact ⟨fun k => (sub_mem_iff_left _ k).1 this, fun k => (sub_mem_iff_right _ k).1 this⟩
  have coker := h.lim_coker S.gens (y := y * z) (a := t) (D := S.w + t) ((full t).const_add (Y.G (Y.Γ (S.w + t)) (Y.im u t ⊔ Y.ideal S.B (S.w + t)))) fun n => by
    let F := Y.Γ t ⊓ back Y.toSpace (g • τ ·) z t n
    have le : Y.times (y n * z n) F ≤ Y.Γ (S.w + t) := Y.times_le.2 fun ξ k => mul_smul (y n) _ ξ ▸ sec_smul (my n).1 k.2.1
    refine (Y.G.anti_right (sup_le_sup_right (Y.times_mono (X := F) inf_le_left) _)).trans
      ((ENNReal.add_le_add_iff_right (Y.ne_top (X' := Y.ideal S.B (S.w + t)) le)).1 ((coker_add _ le _).trans_le ?_))
    rw [← coker_add _ (Y.im_le m.1 t), add_assoc, ← h.im_smul g S.gens m.1, ← G_cl (I := mv g _), ← G_cl (X := Y.times _ F), ← Y.G.self_inf (Y.Γ t)]
    refine add_le_add le_rfl ?_
    simp only [Space.im, Space.times, Y.G.map_left]
    exact (Y.G.triangle _ F _).trans (add_le_add le_rfl ((Y.G.anti_right (Y' := F ⊓ (cl Y.toSpace S.B (S.w + t)).comap (Y.act (y n * z n)))
      fun ξ k => (key r k.1.2).1 k.2).trans (Y.G.self_inf F _).le))
  obtain ⟨L, a, b, c⟩ := ((h.divide S.isGens full my).and <| coker.and <| (eventually_countable_ball gens.count).2 fun q k =>
    (lim_mul_const Y (y * z) (g • q.2)).and <| h.eventually_limit_mem_idealSections (w := S.w + q.1) (x := fun n => (y * z) n * g • q.2) S.gens fun t r =>
      ((full _).comap (h.sym.sec g (gens.mem q k))).mono' fun n ξ x i => by
        rw [Submodule.mem_comap, DistribSMul.toLinearMap_apply, mul_smul, add_assoc]
        exact (key (add_mem (gens.rat q k) r) i).2 ((takes.mv h gens S.gens g).smul ((h.smul_mem_idealSections g gens (gens.secs k)).2 ξ x))).exists
  exact ⟨_, a, .of_gens a.1 (Set.forall_mem_image.2 fun q k => ((c q k).1 ▸ (c q k).2) (mul_mem_sec a.1 (h.sym.sec g (gens.mem q k)))), b.trans (add_zero _).le⟩

end System
end FormsAsCovers.Blur.ModuleRanks.Formula
