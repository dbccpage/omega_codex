import Gln.GaussianModel.FormsAsCovers.RankModules.Koszul.SectionAction
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration

noncomputable section
namespace FormsAsCovers.Labels.Koszul
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tests Finset
open Grand.Variety (Serves late emb)

variable {P A : Type} [Ring A] [MulSemiringAction Laurent.Sym A] {Y : Tests.Space P} {d : ℕ} (F : Filtration Y d A) {H : Y.Convex} (g : Y.under H)

def freshOff (Z : Set Site) (a : ℝ) : Set (F.Alg H) := F.of (a • g) '' {s | s ∈ F.sec ↑(a • g) ∧ Lies Zᶜ s}

def scalars (a : ℝ) : Set (F.Alg H) := F.of (a • g) '' {s | s ∈ F.sec ↑(a • g) ∧ s ∈ Subring.center A}

theorem freshOff_subset (Z a) : freshOff F g Z a ⊆ F.deg H (a • g) := Set.image_subset_iff.2 fun _ _ => Filtration.of_mem ..

def HasSwaps : Prop := ∀ (γ : Laurent.Sym) (s : A), ∃ θ ∈ F.sec 0, ∃ θ' ∈ F.sec 0, θ * θ' = 1 ∧ θ * s * θ' = γ • s

instance {K : Type} [OpField K] (T : Tower K d P) : MulSemiringAction Laurent.Sym T.Ring where
  smul_one γ := funext fun _ => smul_one γ
  smul_mul _ _ _ := funext fun _ => smul_mul' ..

theorem hasSwaps_whole {K : Type} [OpField K] [Algebra ℚ K] (T : Tower K d P) : HasSwaps T.whole := fun γ s => by
  have this n : ∃ θ ∈ (T.X n).𝒜 0, ∃ θ' ∈ (T.X n).𝒜 0, θ * θ' = 1 ∧ θ * s n * θ' = γ • s n := by
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := UltraPower K late) γ ∅ (fun _ => s n) Set.countable_empty (by simp)
    have i : emb _ (T.X n).Lim θ.1 * emb _ _ θ⁻¹.1 = 1 := by rw [← map_mul, θ.mul_inv, map_one]
    exact ⟨_, (T.X n).const_mem θ, _, (T.X n).const_mem θ⁻¹.1, i, (congrArg (· * _) (e 0)).trans ((mul_assoc ..).trans ((congrArg _ i).trans (mul_one _)))⟩
  choose θ a θ' b i e using this
  exact ⟨θ, (Tower.mem_sec T.zero).2 (.of_mem a), θ', (Tower.mem_sec T.zero).2 (.of_mem b), funext i, funext e⟩

variable {F g}

theorem HasSwaps.fix (h : HasSwaps F) (γ : Laurent.Sym) (z : Subring.center A) : γ • z.1 = z := by
  obtain ⟨θ, -, θ', -, i, e⟩ := h γ z
  rw [← e, Subring.mem_center_iff.1 z.2, mul_assoc, i, mul_one]

theorem HasSwaps.copy (h : HasSwaps F) (γ : Laurent.Sym) {D s} (m : s ∈ F.sec D) : γ • s ∈ F.sec D := by
  obtain ⟨θ, a, θ', b, -, e⟩ := h γ s
  simpa [e] using F.mul (F.mul a m) b

theorem isNarrow [Nominal A] (swaps : HasSwaps F) (nef : g.1 ∈ Y.Convex) {Z : Set Site} (cZ : Z.Countable) :
    IsNarrow (freshOff F g Z) (scalars F g) := by
  have fix (γ : Laurent.Sym) (z : Subring.center A) (s : A) : γ • z • s = z • γ • s := (smul_mul' ..).trans (congrArg (· * _) (swaps.fix γ z))
  have copy γ {D s} := swaps.copy (D := D) (s := s) γ
  refine isNarrow_of_step ⟨1, ⟨F.one (by simp), one_mem _⟩, by rw [zero_smul, Filtration.of_one]⟩
    (fun {a b _ _} ⟨y, h, p⟩ ⟨z, k, q⟩ =>
      ⟨y * z, ⟨add_smul a b g ▸ F.mul h.1 k.1, mul_mem h.2 k.2⟩, p ▸ q ▸ Filtration.of_mul h.1 k.1 (add_smul ..).symm⟩)
    (q := d / (d + 1)) ⟨by positivity, by simp [div_lt_one, Nat.cast_add_one_pos]⟩ ?_
  rintro a _ pos ⟨s, ⟨m, l⟩, rfl⟩
  obtain ⟨e, p, rfl⟩ : ∃ e ≥ 0, (d + 1 : ℝ) * e = a := ⟨a / (d + 1), by positivity, by field_simp⟩
  rw [show (d / (d + 1) : ℝ) * ((d + 1) * e) = d * e by field_simp, show (d + 1 : ℝ) * e - d * e = e by ring]
  have deg (n : ℕ) : 0 + n • e • g.1 = ↑(((n : ℝ) * e) • g) := by simp [mul_smul, Nat.cast_smul_eq_nsmul]
  obtain ⟨x, -, mem, exact⟩ := F.params (Y.Convex.smul_mem p nef)
  obtain ⟨b, f, hb, hf, sum⟩ := exact 0 (zero_mem _) (fun T => if T = univ then s else 0) 0
    (fun T => by split_ifs with h; exacts [by rwa [deg, h, card_fin, Nat.cast_succ], zero_mem _]) (fun _ => zero_mem _) <| by
      rw [smul_zero]; exact funext fun T => sum_eq_zero fun i _ => by simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)]
  obtain ⟨γ, same, off⟩ := l.exists_copy cZ (lies_pi.2 fun T => Nominal.lies (b T))
  let n i := RamanujanBound.Koszul.sign i univ • γ • b (univ.erase i)
  have hn i : n i ∈ F.sec ↑(((d : ℝ) * e) • g) := zsmul_mem (copy γ (by rw [← deg]; simpa only [card_erase_of_mem (mem_univ i), card_fin] using! hb (univ.erase i))) _
  have degs : e • g + ((d : ℝ) * e) • g = ((d + 1 : ℝ) * e) • g := by module
  replace hf := copy γ (hf univ)
  rw [deg, card_fin, Nat.cast_succ] at hf
  replace sum : ∑ i, x i * n i + F.X • γ • f univ = s := by
    have := congrArg (γ • · univ) sum
    simpa only [Pi.add_apply, Pi.smul_apply, RamanujanBound.Koszul.d_apply, smul_add, smul_sum, smul_comm γ (_ : ℤ), fix, ↓reduceIte, same, n, mul_smul_comm] using! this
  let Q (s : A) := s ∈ F.sec ↑(((d + 1 : ℝ) * e) • g) ∧
    F.of (((d + 1 : ℝ) * e) • g) s ∈ AddSubgroup.closure {x | ∃ z ∈ scalars F g e, ∃ n ∈ freshOff F g Z (d * e), z * n = x}
  have add s t (h : Q s) (k : Q t) : Q (s + t) := ⟨add_mem h.1 k.1, Filtration.of_add h.1 k.1 ▸ add_mem h.2 k.2⟩
  have null {f} (h : f ∈ F.sec ↑(((d + 1 : ℝ) * e) • g)) : Q (F.X • f) := ⟨Filtration.X_mem h, Filtration.of_X h ▸ zero_mem _⟩
  exact (sum ▸ add _ _ (sum_induction _ Q add (by simpa using null (zero_mem _)) fun i _ => ⟨degs ▸ F.mul (mem i) (hn i), AddSubgroup.subset_closure
    ⟨_, ⟨_, ⟨mem i, (x i).2⟩, rfl⟩, _, ⟨_, ⟨hn i, (lies_pi.1 off _).of fun δ h => (smul_comm ..).trans (congrArg _ h)⟩, rfl⟩,
      (Filtration.of_mul (g := e • g) (mem i) (hn i) degs).symm⟩⟩) (null hf) : Q s).2

theorem isNarrow_whole {K : Type} [OpField K] [Algebra ℚ K] (T : Tower K d P) {H : T.space.Convex} {g : T.space.under H} (nef : g.1 ∈ T.space.Convex)
    {Z : Set Site} (cZ : Z.Countable) : IsNarrow (freshOff T.whole g Z) (scalars T.whole g) :=
  have : Nominal T.Ring := ⟨fun s => by
    choose S c l using fun n => exists_lies (s n)
    exact ⟨_, Set.subset_univ _, Set.countable_iUnion c, fun _ f => funext fun n => (l n).fixed fun _ m => f _ (Set.mem_iUnion_of_mem n m)⟩⟩
  isNarrow (hasSwaps_whole T) nef cZ

end FormsAsCovers.Labels.Koszul
