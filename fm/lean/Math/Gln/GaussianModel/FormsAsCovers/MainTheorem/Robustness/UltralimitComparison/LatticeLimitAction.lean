import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ApproximateSectionsGenericFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LimitModuloNegligible
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.TilingVector

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Filter Topology Model.Over
open FormsAsCovers.Blur.True (Tower Polarised)
open Grand.Variety (emb Consts late ev od ideal)
open QuaternionForms (Gauge moveHom)
open scoped ENNReal
variable {P I K : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {distant : Bool} (Z : Widths X distant) (Q : ℕ → P → ℝ)
local notation "𝔽" => X.self.Fn

variable (I) in
structure LevelIndexing where
  term : I → ℕ
  idx : I → ℕ

structure LevelIndexing.Runs (c : LevelIndexing I) (𝒰 : Ultrafilter I) : Prop where
  term : Tendsto c.term 𝒰 late
  later (j : ℕ → ℕ) : ∀ᶠ q in 𝒰, j (c.term q) ≤ c.idx q

abbrev LevelIndexing.row {α : I → Type} (c : LevelIndexing I) (Q : ℕ → P → ℝ) (Γ : (P → ℝ) → ∀ q, α q) (t : ℚ) (q : I) : α q := Γ ((t : ℝ) • Q (c.idx q)) q

structure Widths.Lattices (c : LevelIndexing I) (𝒰 : Ultrafilter I) {S V : I → Type} [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] (ℓ : ∀ q, Gauge (S q))
    (act : ∀ q, 𝔽 →+* Module.End (S q) (V q)) (Γ : (P → ℝ) → ∀ q, Submodule (S q) (V q)) : Prop where
  runs : c.Runs 𝒰
  maps {D D' s q} : s ∈ X.self.secs D → ∀ ξ ∈ Γ D' q, act q s ξ ∈ Γ (D + D') q
  finite (t) : ulim 𝒰 (fun q => ℓ q (c.row Q Γ t q) ⊥) ≠ ∞
  steady (t : ℚ) : ∀ δ > 0, ∃ ε > (0 : ℝ), ∀ᶠ q in 𝒰, ℓ q (Γ ((t : ℝ) • Q (c.idx q) + ε • Z.W (c.idx q)) q) (c.row Q Γ t q) ≤ δ

def Widths.Exact (ε : ℝ) (a : ℚ) (N : Set 𝔽) : Prop := ∀ᶠ j in atTop, ∃ τ ∈ X.self.secs (ε • Z.W j), IsUnit τ ∧ ∀ s ∈ N, τ * s ∈ X.self.secs ((a : ℝ) • Q j + ε • Z.W j)

def Widths.Keeps (a : ℚ) (z : ℕ → 𝔽) : Prop := ∀ ⦃I : Type⦄ ⦃c : LevelIndexing I⦄ ⦃𝒰⦄ ⦃S V : I → Type⦄ [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] ⦃ℓ⦄
  ⦃act : ∀ q, 𝔽 →+* Module.End (S q) (V q)⦄ ⦃Γ⦄, Z.Lattices Q c 𝒰 ℓ act Γ → ∀ t, ulim 𝒰 (fun q => ℓ q ((c.row Q Γ t q).map (act q (z (c.term q)))) (c.row Q Γ (a + t) q)) = 0

variable {Z Q} {ε : ℝ} {a : ℚ} {c : LevelIndexing I} {𝒰 : Ultrafilter I}

theorem LevelIndexing.Runs.eventually (h : c.Runs 𝒰) {p : ℕ → ℕ → Prop} (k : ∀ᶠ m in late, ∀ᶠ j in atTop, p m j) : ∀ᶠ q in 𝒰, p (c.term q) (c.idx q) := by
  obtain ⟨j, k⟩ := skolem.1 (k.mono fun _ => eventually_atTop.1)
  exact (h.later j).mp ((h.term.eventually k).mono fun _ k => k _)

theorem Widths.Gen.exists_exact {N} (h : Z.Gen ε ((a : ℝ) • Q) N) (p : 0 ≤ a) (mono : Monotone Q) :
    ∃ (trim : 𝔽 → 𝔽) (y : 𝔽), ‖y‖ ≤ 2 * ε ∧ Z.Exact Q ε a (trim '' N) ∧ ∀ s ∈ N, y ∣ s - trim s := by
  obtain ⟨j, k⟩ := h.2.exists
  obtain ⟨_, ⟨σ, m, rfl⟩, -, y, big, small, k⟩ := k.fresh h.1.countable Set.countable_empty
  obtain ⟨z, mz, c, rank, unit⟩ := exists_completion (Divisors.smul_mem h.nonneg (Z.convex j)) m
  obtain ⟨τ, eq⟩ := unit.map X.self.fn
  simp only [Submodule.mem_sup] at k
  choose! β mβ r mr k using k
  obtain ⟨w, a₁, a₂, nw⟩ := Grand.Variety.exists_ideal_sup X.self.C y (X.self.fn (z * X.self.const c))
  refine ⟨(τ⁻¹ * β ·), τ⁻¹ * w, (rank_mul_le_right ..).trans (nw.trans ?_), (eventually_ge_atTop j).mono fun i l => ?_, fun s i => ?_⟩
  · grw [map_mul, rank_mul_le_right, fn_const, OpHom.rank_map]; linarith [show 1 - ε ≤ ‖X.self.fn σ‖ from big]
  · have le := smul_le_smul_of_nonneg_left (Z.mono l) h.nonneg
    refine ⟨τ, IsCleared.sections_le_of_le le ⟨_, add_mem m (by simpa using X.self.all.mul mz (Free.const_mem _ c)), eq.symm⟩, τ.isUnit, Set.forall_mem_image.2 fun s m => ?_⟩
    exact IsCleared.sections_le_of_le (add_le_add (smul_le_smul_of_nonneg_left (mono l) (Rat.cast_nonneg.2 p)) le) (by simpa using mβ s m)
  rw [show s - τ⁻¹ * β s = τ⁻¹ * (τ * s - β s) by simp [mul_sub], eq, map_add, add_mul, ← show _ = X.self.fn σ * s from k s i, add_assoc, add_sub_cancel_left]
  exact mul_dvd_mul_left _ (dvd_add (a₁ (mr s i)) (a₂ (dvd_mul_right ..)))

theorem null_le {f g k : I → ℝ≥0∞} (a : ulim 𝒰 g = 0) (b : ulim 𝒰 k = 0) (l : ∀ q, f q ≤ g q + k q) : ulim 𝒰 f = 0 := bot_unique ((ultralimit_mono₂ l).trans (by simp [ultralimit_add₂, a, b]))

namespace Widths.Lattices
variable {S V : I → Type} [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] {ℓ : ∀ q, Gauge (S q)} {act : ∀ q, X.self.Fn →+* Module.End (S q) (V q)} {Γ}
  (h : Z.Lattices Q c 𝒰 ℓ act Γ)
include h

theorem mono {D D'} (l : D ≤ D') (q) : Γ D q ≤ Γ D' q := fun ξ m => by simpa using h.maps (IsCleared.sections_le_of_le (sub_nonneg.2 l) (emb_const_mem_sections (Y := X.self) 1)) ξ m
theorem full (D q) (a : X.self.C) : ∀ ξ ∈ Γ D q, act q (emb _ _ a) ξ ∈ Γ D q := by simpa using h.maps (D' := D) (q := q) (emb_const_mem_sections a)
theorem move (J) : Z.Lattices Q c 𝒰 ℓ (fun q => (act q).comp (moveHom J)) Γ := { h with maps := fun m => h.maps (move_mem_sections_of_mem J m) }

theorem null {Y : ∀ q, Submodule (S q) (V q)} {t : ℚ} (k : ∀ ε > (0 : ℝ), ∀ᶠ q in 𝒰, ∃ τ ∈ X.self.secs (ε • Z.W (c.idx q)), IsUnit τ ∧
    ∀ ξ ∈ Y q, act q τ ξ ∈ Γ ((t : ℝ) • Q (c.idx q) + ε • Z.W (c.idx q)) q) : ulim 𝒰 (fun q => ℓ q (Y q) (c.row Q Γ t q)) = 0 := ultralimit_eq_zero_iff.2 fun δ p => by
  obtain ⟨ε, p, near⟩ := h.steady t δ p
  filter_upwards [near, k ε p, (tendsto_ultralimit₂ ..).eventually_ne (h.finite t)] with q near ⟨τ, m, unit, k⟩ fin
  have inj := ((Module.End.isUnit_iff _).1 (unit.map (act q))).1
  have a := (ℓ q).add_of_le (Submodule.map_le_iff_le_comap.2 (h.maps (D' := (t : ℝ) • Q (c.idx q)) m)) bot_le
  rw [add_comm (ε • _), ← (ℓ q).add_of_le (h.mono (le_add_of_nonneg_right (smul_nonneg p.le (Z.nonneg _))) q) bot_le, (ℓ q).map_left, Submodule.comap_bot,
    LinearMap.ker_eq_bot.2 inj, ENNReal.add_left_inj fin] at a
  exact ((ℓ q).map_eq inj ..).ge.trans (((ℓ q).mono_left (Submodule.map_le_iff_le_comap.2 k)).trans (a.trans_le near))
end Widths.Lattices

theorem Widths.keeps_of_exact {z : ℕ → 𝔽} (k : ∀ ε > 0, ∀ᶠ m in late, Z.Exact Q ε a {z m}) : Z.Keeps Q a z := fun _ _ _ _ _ _ _ _ _ _ _ h t =>
  h.null fun ε p => (h.runs.eventually (k ε p)).mono fun q ⟨τ, m, u, k⟩ => ⟨τ, m, u, Set.forall_mem_image.2 fun ξ i => by
    simpa [add_smul, add_right_comm] using h.maps (k _ rfl) ξ i⟩

theorem Widths.Exact.mono {δ N} (h : Z.Exact Q ε a N) (l : ε ≤ δ) : Z.Exact Q δ a N := Eventually.mono h fun j ⟨τ, m, u, k⟩ =>
  have le := smul_le_smul_of_nonneg_right l (Z.nonneg j)
  ⟨τ, IsCleared.sections_le_of_le le m, u, fun s i => IsCleared.sections_le_of_le (add_le_add le_rfl le) (k s i)⟩

variable [OpField K] {Y : Polarised K Unit e} (f : Y.F →ₒ X.self.Fn)

def Terms : Subring ((ℕ → 𝔽) × Y.Lim) := RingHom.eqLocus ((UltraPower.mk late).comp (.fst ..)) ((UltraPower.map late f).toRingHom.comp (.snd ..))

namespace Terms
def seq : Terms f →+* ℕ → 𝔽 := (RingHom.fst ..).comp (Subring.subtype _)
def lim : Terms f →+* Y.Lim := (RingHom.snd ..).comp (Subring.subtype _)
theorem mk_seq (z) : UltraPower.mk late (seq f z) = UltraPower.map late f (lim f z) := z.2

variable (Z Q) in
def good [NeZero e] : Graded ℚ (Terms f) where
  sec a := ((sections Y.Lim).sec a).comap (lim f).toAddMonoidHom ⊓ .ofSub {z | Z.Keeps Q a (seq f z)} ⟨0, by simp [Widths.Keeps]⟩ fun x p y k _ _ _ _ _ _ _ _ ℓ _ _ h t =>
    null_le (p h t) (k h t) fun q => le_trans ((ℓ q).mono_left (Submodule.map_le_iff_le_comap.2 fun ξ m => by
      simpa using Submodule.add_mem_sup (Submodule.mem_map_of_mem m) (neg_mem (Submodule.mem_map_of_mem m)))) ((ℓ q).sup_le_add ..)
  one_mem := ⟨(sections Y.Lim).one_mem, by change Z.Keeps ..; simp [Widths.Keeps, Module.End.one_eq_id]⟩
  mul_mem {a b x y} p k := ⟨(sections Y.Lim).mul_mem p.1 k.1, fun _ _ _ _ _ _ _ _ ℓ _ _ h t => null_le (k.2 h t) (p.2 h (b + t)) fun q => by
    rw [add_assoc, map_mul, Pi.mul_apply, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]; exact ((ℓ q).triangle ..).trans (add_le_add ((ℓ q).map_le ..) le_rfl)⟩
end Terms

variable {f} [NeZero e] (h : Z.Holds f Y.tower Q)
include h

theorem Widths.Holds.exists_good {s} (m : s ∈ (sections Y.Lim).sec a) : ∃ z ∈ (Terms.good Z Q f).sec a, Terms.lim f z = s := by
  obtain neg | p := lt_or_ge a 0; · exact ⟨0, zero_mem _, (Models.section_eq_zero m neg).symm⟩
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  obtain ⟨z, spec⟩ := exists_diagonal (l := late) (W := fun _ => 𝔽) (ι := Set.Ioi (0 : ℚ)) (tendsto_id'.2 Nat.hyperfilter_le_atTop)
    (Q := fun η i z => Z.Exact Q η.1 a {z} ∧ ‖f (s i) - z‖ ≤ η.1) fun t => by
    obtain ⟨η, z, le⟩ := (t.eventually_all.2 fun i _ => eventually_le_nhds (Rat.cast_pos (K := ℝ) |>.2 i.2)).exists_gt
    refine (h.terms (fun i => Set.finite_singleton (s i)) (Y.tower.terms_of_mem m) p (half_pos z)).mono fun i k => ?_
    rw [Set.image_singleton] at k
    obtain ⟨trim, y, l, k, dvd⟩ := k.exists_exact p h.mono
    obtain ⟨r, e⟩ := dvd _ rfl
    exact ⟨_, fun j m => ⟨Set.image_singleton ▸ k.mono (by linarith [le j m]), by grw [e, rank_mul_le_left]; linarith [le j m]⟩⟩
  refine ⟨⟨(z, .mk late s), .symm (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)))⟩, ⟨m, Widths.keeps_of_exact fun ε p => ?_⟩, rfl⟩ <;>
    obtain ⟨η, p, l⟩ := exists_pos_rat_lt p
  · change ‖UltraPower.map late f (.mk late s) - .mk late z‖ ≤ ε
    rw [UltraPower.map_mk, ← map_sub]; exact le_of_tendsto (UltraPower.tendsto_rank late _) ((spec ⟨η, p⟩).mono fun _ k => k.2.trans l.le)
  · exact (spec ⟨η, p⟩).mono fun _ k => k.1.mono l.le

variable {S V : I → Type} [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] {T : Limit S} {act : ∀ q, X.self.Fn →+* Module.End (S q) (V q)} {Γ}
  (L : Z.Lattices Q c T.𝒰 T.ℓ act Γ)

namespace Widths.Lattices
abbrev action : Action 𝔽 V T := ⟨c.term, act, L.runs.term⟩

omit h in
theorem isEven (t) : L.action.IsEven (c.row Q Γ t) := L.action.isEven X.self.C (L.finite t) fun q => L.full _ q

abbrev ambient : Ambient Y.Lim (∀ q, S q) where
  V := L.action.Far
  act := L.action.hom.comp (UltraPower.map late f).toRingHom
  Γ t := L.action.sub (c.row Q Γ t)
  maps a b s m := by
    obtain ⟨z, good, rfl⟩ := h.exists_good m
    simpa [Terms.mk_seq] using L.action.map_sub_le (good.2 L a)

theorem ambient_act (z) : (L.ambient h).act (Terms.lim f z) = L.action.hom (.mk late (Terms.seq f z)) := congrArg L.action.hom (Terms.mk_seq f z).symm
end Widths.Lattices
end FormsAsCovers.Summit.Robustness.Bridge
