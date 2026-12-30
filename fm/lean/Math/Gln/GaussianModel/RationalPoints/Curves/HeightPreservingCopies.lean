import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι]

structure Copy.Exact (c : Copy L' L) : Prop where
  isBundleIffOfDom {ι : Type} [Finite ι] {Y : L'.Sub ι} : c.dom Y → (Bdl (c Y) ↔ Bdl Y)
  ht_eq {ι : Type} [Finite ι] {Y : L'.Sub ι} : c.dom Y → Bdl Y → ht (c Y) = ht Y

theorem Copy.on (c : Copy L' L) {Y : L'.Sub ι} {S} (d : c.dom Y) : On S Y → On S (c Y) :=
  fun ⟨T, l, n, e⟩ => ⟨T, l, n, fun g h => by rw [← c.map_perm g d, e g h]⟩

theorem Copy.exists_exact {P : Lin} [World P] (i : Ext P L') (j : Ext P L) :
    ∃ c : Copy L' L, c.Exact ∧ c.dom = .image i.toHom ⊤ ∧ ∀ {ι : Type} [Finite ι] (X : P.Sub ι), c (i X) = j X := by
  choose F e using fun (ι : Type) [Finite ι] => (i.isometry (ι := ι)).injective.hasLeftInverse
  simp only [Function.LeftInverse] at e
  refine ⟨⟨.image i.toHom ⊤, Class.closed_top.image i.toEmb, fun g _ ⟨Z, _, e⟩ => ⟨_, trivial, e ▸ i.map_perm g Z⟩,
    ⟨⟨fun Y => j (F _ Y), ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, rfl, fun X => congrArg (j ·) (e _ X)⟩
  · rintro ι _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; simp only [← Hom.map_inf, e]
  · rintro ι κ _ _ f _ ⟨X, -, rfl⟩; simp only [← Hom.map_map, e]
  · rintro ι κ _ _ f _ ⟨X, -, rfl⟩; simp only [← Hom.map_comap, e]
  · rintro ι _ _ ⟨X, -, rfl⟩; simp [e]
  · rintro ι _ g _ ⟨X, -, rfl⟩; simp only [← Ext.map_perm, e]
  all_goals rintro ι _ _ ⟨X, -, rfl⟩; simp +contextual [e, Ext.bdl_iff, Ext.ht_eq]

namespace Ext
variable (φ : Ext L L')

def exactCopies : Filter (Copy L' L) := φ.copies ⊓ 𝓟 {c | c.Exact}

instance : CountableInterFilter φ.exactCopies := inferInstanceAs (CountableInterFilter (_ ⊓ _))

theorem exactCopies_le : φ.exactCopies ≤ φ.copies := inf_le_left

theorem eventually_exact : ∀ᶠ c in φ.exactCopies, c.Exact := mem_inf_of_right (mem_principal_self _)
theorem exact_dom (Y : L'.Sub ι) : ∀ᶠ c in φ.exactCopies, c.dom Y := φ.exactCopies_le (φ.eventually_dom Y)
theorem exact_fix (X : L.Sub ι) : ∀ᶠ c : Copy L' L in φ.exactCopies, c (φ X) = X := φ.exactCopies_le (φ.eventually_fix X)

theorem neBot_exactCopies [Integers.Large L] (k : φ.KeepsSlopes) (s : (Neutral : Class L').HasSwaps) : φ.exactCopies.NeBot := by
  refine inf_principal_neBot_iff.2 fun t ht => ?_
  obtain ⟨S, sub, c, le⟩ := mem_countableGenerate_iff.1 ht
  obtain ⟨f, hf⟩ := (c.insert .univ).exists_eq_range (Set.insert_nonempty ..)
  have ex n : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι) (D : ι → L.Div) (Y : L'.Sub ι), ∀ c : Copy L' L,
      (c.dom Y ∧ c (φ X) = X ∧ ∀ Z, c.dom Z → vol D (c Z) = vol (fun i => φ.div (D i)) Z) → c ∈ f n := by
    obtain e | ⟨⟨ι, X, D, Y⟩, e⟩ := Set.insert_subset_insert sub (hf ▸ Set.mem_range_self n)
    exacts [⟨Unit, inferInstance, ⊥, 0, ⊥, by simp [e]⟩, ⟨ι, ‹_›, X, D, Y, fun _ h => e ▸ h⟩]
  choose σ _ X D Y mem using ex
  obtain ⟨V, hV⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : Σ n, σ n => D p.1 p.2)
  choose e he using fun n i => hV ⟨⟨n, i⟩, rfl⟩
  obtain ⟨P, _, i, j, -, -, -, h⟩ := Integers.Large.copy φ k s X V Y
  choose y x U u v using h
  obtain ⟨c, exact, dom, eq⟩ := Copy.exists_exact i j
  refine ⟨c, le fun s hs => ?_, exact⟩
  obtain ⟨n, rfl⟩ : s ∈ Set.range f := hf ▸ Set.mem_insert_of_mem _ hs
  obtain ⟨Z, a, b⟩ := x n
  refine mem n c ⟨by simpa [dom] using y n, by rw [← a, eq, b], fun Z d => ?_⟩
  obtain ⟨X, -, rfl⟩ := dom.le d
  rw [← show (fun i => V (e n i)) = D n from funext (he n)]; simp only [← u, i.vol_eq]; simp only [← v, eq, j.vol_eq]

end Ext
end GaussianFoundations
