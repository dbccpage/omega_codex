import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Hull
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.NarrowSections

noncomputable section
namespace FormsAsCovers.Summit.Model
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Finset
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) {D U : P → ℝ} {c : ℝ}

theorem vol_smul (u : IsConvex U) (p : 0 ≤ c) : X.vol (c • U) = c ^ d * X.vol U := by
  obtain ⟨⟨Q, h⟩, q, -, l, t⟩ := And.intro (X.exists_near u) c.exists_seq_rat_strictAnti_tendsto
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  have z n : 0 ≤ q n := mod_cast p.trans (l n).le
  exact tendsto_nhds_unique (h.smul z t).tendsto (((t.pow d).mul h.tendsto).congr fun n => (Variety.vol_smul _ (h.2 n) (z n)).symm)

structure IsBig (U : P → ℝ) : Prop where
  convex : IsConvex U
  nonneg : 0 ≤ U
  pos : 0 < X.vol U

theorem isBig_first : X.IsBig X.first := ⟨X.isConvex_first, X.first_nonneg, X.vol_first⟩

variable {X}

theorem IsBig.smul (h : X.IsBig U) (p : 0 < c) : X.IsBig (c • U) :=
  ⟨Divisors.smul_mem p.le h.1, smul_nonneg p.le h.2, X.vol_smul h.1 p.le ▸ mul_pos (pow_pos p d) h.3⟩

theorem exists_convex_ge {H : (convex P).Convex} (g : Deg H) : ∃ U, IsConvex U ∧ g.1 ≤ U := by
  obtain ⟨c, a, b⟩ := g.2
  obtain ⟨⟨M, l⟩, N, k⟩ := And.intro (Divisors.exists_le a) (Divisors.exists_le b)
  refine ⟨|M + N| • majorant, Divisors.smul_mem (abs_nonneg _) Divisors.majorant_mem, fun p => ?_⟩
  have x := abs_le.1 (l p); have y := abs_le.1 (k p); have := mul_le_mul_of_nonneg_right (le_abs_self (M + N)) (majorant_pos p).le
  dsimp at x y ⊢; linarith [x.1, x.2, y.1, y.2]

namespace Over
variable (Y : X.Over) {H : (convex P).Convex}

instance : Y.all.IsWhole := ⟨rfl⟩

theorem sec_le : Monotone Y.all.sec := Tests.Tower.sec_mono (T := Y.tower)

theorem const_mem_sec (c) : Y.const c ∈ Y.all.sec 0 := (Tests.Tower.mem_sec (T := Y.tower) .zero).2 (.of_mem fun n => (Y.variety n).const_mem _)

theorem exists_central (u : IsConvex U) : ∃ z : Subring.center Y.Ring, z.1 ∈ Y.all.sec U ∧ IsUnit z.1 := by
  obtain ⟨Q, q⟩ := X.exists_near u
  choose φ _ l using fun n => (q.2 n).exists_vertex 0
  exact ⟨Tests.Tower.scalar (T := Y.tower) fun n => Tests.Sec.cenUnit _ (φ n),
    (Tests.Tower.mem_sec (T := Y.tower) q).2 (.of_mem fun n => (Y.variety n).unit_mem (l n)), Pi.isUnit_iff.2 fun n => (Y.variety n).unit.val_isUnit _⟩

theorem hasSwaps : Labels.Koszul.HasSwaps Y.all := Labels.Koszul.hasSwaps_whole Y.tower

def narrow (H : (convex P).Convex) : Language.Thick.Narrow (Y.all.deg H) (Y.all.axes H).h :=
  Language.Thick.narrow H Y.hasSwaps (Language.Thick.commute_tower Y.tower) fun u => let ⟨_, h⟩ := Y.exists_central u; ⟨_, h⟩

variable {Y}

theorem mem_of_isChart {x} : Y.all.IsChart U x → ∀ i, (x i).1 ∈ Y.all.sec U := by
  rintro ⟨L, x, l, h, rfl⟩ i; exact (Tests.Tower.mem_sec l).2 (.of_mem fun n => (h n).mem i)

theorem koszul_of_isChart {x} (h : Y.all.IsChart U x) (q : IsConvex D) {c : Finset (Fin (d + 1)) → Y.Ring} (m : ∀ T, c T ∈ Y.all.sec (D + #T • U))
    (z : Koszul.d x c = 0) : ∃ b : _ → Y.Ring, (∀ T, b T ∈ Y.all.sec (D + #T • U)) ∧ Koszul.d x b = c := by
  obtain ⟨⟨L, x, l, k, rfl⟩, Q, q⟩ := And.intro h (X.exists_near q)
  exact Tests.Tower.koszul (T := Y.tower) k l q m z

variable {M N : Y.Mod H} {a b c : Deg H} {s t : Y.Ring}

theorem const_mem_sub (c) (a : Deg H) : Y.const c ∈ Y.all.sec ↑(a - a) := by simpa using Y.const_mem_sec c

theorem mul_mul (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(c - b)) (v) : mul M b c t (mul M a b s v) = mul M a c (t * s) v :=
  congr($(Tests.Filtration.act_of M m n) v)

theorem map_mul_apply (f : M ⟶ N) (v) : f.app b (mul M a b s v) = mul N a b s (f.app a v) := congr($(f.comm a b _) v)

theorem IsOver.finite (h : IsOver M a) : Rk (⊤ : Submodule Y.Cᵐᵒᵖ (M.obj a)) ⊥ ≠ ∞ := by
  obtain ⟨n, ι, z, -⟩ := h
  rw [← Rk.range_add_ker ι, z]; simp

theorem IsOver.sub (h : IsOver M a) (f : N ⟶ M) (z : Rk (f.app a).hom.ker ⊥ = 0) : IsOver N a :=
  let ⟨n, _, h⟩ := h; ⟨n, _, IsEven.sub (ρ := fun c => mul M a a (Y.const c)) (ρ' := fun c => mul N a a (Y.const c)) h z fun _ => map_mul_apply f⟩

theorem IsOver.quot (h : IsOver M a) (f : M ⟶ N) (z : Rk ⊤ (f.app a).hom.range = 0) : IsOver N a := let ⟨n, _, h⟩ := h
  ⟨n, IsEven.quot (ρ := fun c => mul M a a (Y.const c)) (ρ' := fun c => (mul N a a (Y.const c)).hom) h (UltraPower.mk_surjective late) z fun _ => map_mul_apply f⟩

end Over
end FormsAsCovers.Summit.Model
