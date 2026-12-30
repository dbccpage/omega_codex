import Gln.GaussianModel.Ramanujan.Variety.Koszul.GradedComplex
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Stalks
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms

noncomputable section

namespace RamanujanBound.Variety.Mod
open Finset CategoryTheory Function

section
variable {k : Type} [CommRing k] {X : Variety k} {σ : Type} [Fintype σ] [LinearOrder σ] {M N : X.Mod} {s : σ → X.Form} {g : X.G}

theorem Good.bot {i : ℕ} (h : M.Good g) (hi : i ≠ 0) : (M.H i).deg g = ⊥ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact h.higher i

theorem Good.toCohomology_injective_of_good (h : M.Good g) : ∀ m ∈ M.deg g, M.toH m = 0 → m = 0 := fun _ hm z => h.eq_zero hm (toH_eq_zero.1 z)

theorem Good.toCohomology_surjective_of_good (h : M.Good g) : ∀ c ∈ (M.H 0).deg g, ∃ m, M.toH m = c := fun _ hc => (h.exists hc).imp fun _ => And.right

theorem Good.toCohomology_injective_submodule (h : M.Good g) (S : Submodule X.A M) (m : S) (hm : m.1 ∈ M.deg g) (z : X.toH S m = 0) : m = 0 :=
  Subtype.ext (h.toCohomology_injective_of_good _ hm (by simpa using congrArg (X.mapH 0 S.subtype) z))

theorem Good.toCohomology_surjective_ker (hM : M.Good g) (hN : N.Good g) (f : M ⟶ N) {c} (hc : c ∈ ((ker f).H 0).deg g) : ∃ m, X.toH (ker f) m = c := by
  obtain ⟨m, hm, e⟩ := hM.exists ((mapH (M.incl f.hom.ker) 0).map_mem hc)
  refine ⟨⟨m, hN.toCohomology_injective_of_good _ (f.map_mem hm) ?_⟩, (ShortExact.sub (X := X) f.hom.ker).injective (by simpa using e)⟩
  simpa [mapH_mapH, LinearMap.comp_ker_subtype] using congrArg (X.mapH 0 f.hom) e

theorem exists_class {K : ℕ → X.Mod} (d : ∀ p, K p ⟶ K (p + 1)) (dd : ∀ p c, d (p + 1) (d p c) = 0)
    (ex : ∀ p, X.ExactOn .univ (d p).hom (d (p + 1)).hom) (i : ℕ) :
    ∃ l : ker (d (i + 1)) ⟶ (ker (d 0)).H (i + 1), ∀ g, (∀ p, (K p).Good g) → (∀ y ∈ ((ker (d 0)).H (i + 1)).deg g, ∃ c, l c = y) ∧
      ∀ c ∈ (ker (d (i + 1))).deg g, l c = 0 ↔ ∃ b, d i b = c.1 := by
  have short {K : ℕ → X.Mod} (d : ∀ p, K p ⟶ K (p + 1)) (dd : ∀ c, d 1 (d 0 c) = 0) (ex : X.ExactOn .univ (d 0).hom (d 1).hom) :
      X.ShortExact (incl _ (d 0).hom.ker).hom (lift (d 0) (d 1).hom.ker dd).hom :=
    .of_on (.of_injective Subtype.val_injective) (.of_exact fun x => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map (d 0).hom x))
      ((exactOn_iff_surjOn dd).1 ex)
  induction i generalizing K with
  | zero =>
    have E := short d (dd 0) (ex 0)
    refine ⟨toH _ ≫ E.delta 0, fun g h => ⟨fun y hy => ?_, fun c hc => ⟨fun z => ?_, fun ⟨b, e⟩ => (E.exact₃ 0 _).2 ⟨X.toH _ b, ?_⟩⟩⟩⟩
    · obtain ⟨c, hc, rfl⟩ := E.exists₁ hy (((h 0).higher 0).le ((mapH _ 1).map_mem hy))
      exact ((h 1).toCohomology_surjective_ker (h 2) (d 1) hc).imp fun _ => congrArg (E.δ 0)
    · obtain ⟨b, hb, e⟩ := E.exists₃ ((toH _).map_mem hc) z
      obtain ⟨m, hm, rfl⟩ := (h 0).exists hb
      exact ⟨m, congrArg Subtype.val (sub_eq_zero.1 ((h 1).toCohomology_injective_submodule _ (lift (d 0) (d 1).hom.ker (dd 0) m - c) (sub_mem ((d 0).map_mem hm) hc)
        (by rw [map_sub, ← mapH_toH]; exact sub_eq_zero.2 e)))⟩
    · exact (mapH_toH ..).trans (congrArg (X.toH _) (Subtype.ext e))
  | succ i ih =>
    have E := short d (dd 0) (ex 0)
    obtain ⟨l, hl⟩ := ih (K := fun p => K (p + 1)) (fun p => d (p + 1)) (fun _ => dd _) fun _ => ex _
    refine ⟨l ≫ E.delta _, fun g h => ?_⟩
    obtain ⟨onto, zero⟩ := hl g fun _ => h _
    refine ⟨fun y hy => ?_, fun c hc => .trans ⟨fun z => ?_, fun z => (congrArg (E.δ _) z).trans (map_zero _)⟩ (zero c hc)⟩
    · obtain ⟨c, hc, rfl⟩ := E.exists₁ hy (((h 0).higher _).le ((mapH _ _).map_mem hy))
      exact (onto c hc).imp fun _ => congrArg (E.δ _)
    · obtain ⟨b, hb, e⟩ := E.exists₃ (l.map_mem hc) z
      rw [← e, show b = 0 from ((h 0).higher _).le hb, map_zero]

theorem exists_class_succ (M : X.Mod) (hs : X.NoZero s) (i : ℕ) : ∃ l : ker (M.koszulD s (i + 2)) ⟶ M.H (i + 1),
    ∀ g, (∀ T : Finset σ, T.Nonempty → M.Good (g + ∑ j ∈ T, (s j).deg)) → (∀ y ∈ (M.H (i + 1)).deg g, ∃ c, l c = y) ∧
      ∀ c ∈ (ker (M.koszulD s (i + 2))).deg g, l c = 0 ↔ ∃ b, M.koszulD s (i + 1) b = c.1 := by
  obtain ⟨l, hl⟩ := exists_class (K := fun p => M.koszul s (p + 1)) (fun p => M.koszulD s (p + 1)) (fun _ => koszulD_koszulD)
    (fun _ => exactOn_koszulD.mono hs.subset) i
  let e := isoOfBijective (mapH (M.toCycles s) (i + 1)) (mapH_bijective (isoOn_toCycles.mono hs.subset) _)
  refine ⟨l ≫ e.inv, fun g h => ?_⟩
  obtain ⟨onto, zero⟩ := hl g fun p => good_pi.2 fun T => good_twist.2 (h T (card_pos.1 (by omega)))
  exact ⟨fun y hy => (onto _ (e.hom.map_mem hy)).imp fun _ h => (congrArg e.inv.hom h).trans (inv_hom_apply e y),
    fun c hc => (equiv e).symm.map_eq_zero_iff.trans (zero c hc)⟩

theorem exists_class_zero (M : X.Mod) (hs : X.NoZero s) : ∃ l : ker (M.koszulD s 1) ⟶ M.H 0, (∀ m, l (M.toCycles s m) = M.toH m) ∧
    ∀ g, (∀ T : Finset σ, T.Nonempty → M.Good (g + ∑ j ∈ T, (s j).deg)) → (∀ y ∈ (M.H 0).deg g, ∃ c, l c = y) ∧
      ∀ c ∈ (ker (M.koszulD s 1)).deg g, l c = 0 → c = 0 := by
  let e := isoOfBijective (mapH (M.toCycles s) 0) (mapH_bijective (isoOn_toCycles.mono hs.subset) _)
  refine ⟨toH _ ≫ e.inv, fun m => (congrArg e.inv.hom (mapH_toH _ m).symm).trans (inv_hom_apply e _), fun g h => ?_⟩
  have good p : (M.koszul s (p + 1)).Good g := good_pi.2 fun T => good_twist.2 (h T (card_pos.1 (by omega)))
  exact ⟨fun y hy => ((good 0).toCohomology_surjective_ker (good 1) _ (e.hom.map_mem hy)).imp fun _ h => (congrArg e.inv.hom h).trans (inv_hom_apply e y),
    fun c hc z => (good 0).toCohomology_injective_submodule _ c hc ((equiv e).symm.map_eq_zero_iff.1 z)⟩

end

theorem exists_koszulClass {k : Type} [Field k] {X : Variety k} {σ : Type} [Fintype σ] [LinearOrder σ] {M : X.Mod} {s : σ → X.Form} {g : X.G}
    (hs : X.NoZero s) (h : ∀ T : Finset σ, T.Nonempty → M.Good (g + ∑ j ∈ T, (s j).deg)) (i : ℕ) :
    ∃ l : (Finset σ → M) →ₗ[k] (M.H i).deg g, ∀ c, M.Cochain s (i + 1) g c → Koszul.d (fun j => (s j).val) c = 0 → l c = 0 →
      ∃ b, Koszul.d (fun j => (s j).val) b = c := by
  let Z := ker (M.koszulD s (i + 1))
  obtain ⟨l, hl⟩ : ∃ l : Z ⟶ M.H i, ∀ c ∈ Z.deg g, l c = 0 → ∃ b, Koszul.d (fun j => (s j).val) b = M.pad s _ c.1 := by
    cases i with
    | zero => exact (M.exists_class_zero hs).imp fun l hl c hc z => ⟨0, by simp [(hl.2 g h).2 c hc z]⟩
    | succ i =>
      refine (M.exists_class_succ hs i).imp fun l hl c hc z => ?_
      obtain ⟨b, e⟩ := ((hl g h).2 c hc).1 z
      exact ⟨_, (pad_koszulD b).symm.trans (congrArg _ e)⟩
  obtain ⟨r, hr⟩ := ((M.pad s _ ∘ₗ (M.koszulD s (i + 1)).hom.ker.subtype).restrictScalars k ∘ₗ (Z.deg g).subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (pad_injective.comp (Subtype.val_injective.comp Subtype.val_injective)))
  refine ⟨l.part g ∘ₗ r, fun c hc z e => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hc.exists_pad
  let c : Z.deg g := ⟨⟨b, koszulD_eq_zero.2 z⟩, hb⟩
  exact hl c.1 hb (congrArg Subtype.val ((congrArg (l.part g) (LinearMap.congr_fun hr c)).symm.trans e))

end RamanujanBound.Variety.Mod
