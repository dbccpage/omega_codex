import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.StableRelations
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Defs

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations GaussianFoundations.Galois Maass Finset

variable [Datum] {K L : Lin} [Tensor K] [Tensor L] {𝒞 : Coords K} {ι : Type} (j : SitedFieldEmbedding K L) {Q : ∀ n, Partition K (Fin (n + 1))}

abbrev Letter.up (l : 𝒞.Letter ι) : (𝒞.map j).Letter ι := ⟨l.side, l.coord, l.isogeny, l.scale, l.shift⟩

abbrev Letter.down (l : (𝒞.map j).Letter ι) : 𝒞.Letter ι := ⟨l.side, l.coord, l.isogeny, l.scale, l.shift⟩

theorem Letter.isMean_up {l : 𝒞.Letter ι} {y S X} :
    (l.up j).IsMean (fun n => (Q n).image j.toEmb) y S X ↔ ∃ Y, l.IsMean Q y S Y ∧ X = fun u => j (Y u) := by
  have e n h : ((Q n).image j.toEmb).image (perm h) = ((Q n).image (perm h)).image j.toEmb := by ext1; simp
  constructor
  · rintro ⟨n, _, v, g, T, s, o, q, x, h, rfl⟩
    rw [e] at q x
    refine ⟨_, ⟨n, _, v, g, T, s, by simpa using o, fun a => j.on_iff.1 (q a), fun _ => rfl, h, rfl⟩, funext fun u => ?_⟩
    rw [x, j.map_perm, Partition.map_mix _ j.toEmb]; rfl
  · rintro ⟨Y, ⟨n, _, v, g, T, s, o, q, x, h, rfl⟩, rfl⟩
    refine ⟨n, _, v, g, T, s, fun _ _ _ => j.on (o ..), q.emb j, fun u => ?_, h, (e n h).symm⟩
    dsimp only; rw [x, j.map_perm, Partition.map_mix _ j.toEmb]; rfl

variable [Complete K] [Complete L] [Fintype ι] {C : ℝ} {k : 𝒞.A → ℝ → ℝ} {V : 𝒞.A → ℝ → Set Addr}

omit [Datum] in
theorem _root_.SteinbergRankThree.Separation.lower_le_map {B : Type} (p : B → Prop) (X : B → K.Sub Unit) (O) :
    (∀ Y, (∀ b, p b → Y ≤ j (X b)) → Y ≤ O) ↔ j (⨅ b : {b // p b}, X b) ≤ O := by
  rw [j.map_iInf]; exact ⟨fun h => h _ fun b q => iInf_le_of_le ⟨b, q⟩ le_rfl, fun h Y l => h.trans' (le_iInf fun b : {b // p b} => l b.1 b.2)⟩

theorem Bezout.of_map (h : (𝒞.map j).Bezout ι C k V fun n => (Q n).image j.toEmb) : 𝒞.Bezout ι C k V Q := by
  intro y I _ l X S α η H d c s o t p n u O car
  have := h y I (fun i => (l i).up j) (fun i u => j (X i u)) S α η
    (fun i => ⟨(Letter.isMean_up j).2 ⟨X i, (H i).1, rfl⟩, by simpa using (H i).2⟩) d c s o t p n u fun m => j (O m)
  refine (dependent_map j).1 (this fun m v i => ?_)
  obtain ⟨w, a, e⟩ := car m v i
  refine ⟨w, a, ?_⟩
  simp only [← j.map_finsetSup]
  exact (lower_le_map j ..).2 (j.mono (e _ fun J q => iInf_le_of_le ⟨J, q⟩ le_rfl))

theorem Bezout.map (h : 𝒞.Bezout ι C k V Q) : (𝒞.map j).Bezout ι C k V fun n => (Q n).image j.toEmb := by
  intro y I _ l X S α η H d c s o t p n u O car
  choose Y mean e using fun i => (Letter.isMean_up j (l := (l i).down j)).1 (H i).1
  obtain rfl := funext e
  have := h y I (fun i => (l i).down j) Y S α η (fun i => ⟨mean i, by simpa using (H i).2⟩) d c s o t p n u fun m => ⨆ X : {X // j X ≤ O m}, X.1
  refine ((dependent_map j).2 (this fun m v i => ?_)).mono fun m => by simp
  obtain ⟨w, a, e⟩ := car m v i
  refine ⟨w, a, fun Z z => le_iSup_of_le ⟨Z, ?_⟩ le_rfl⟩
  simp only [← j.map_finsetSup] at e
  rw [lower_le_map] at e
  exact e.trans' (j.mono (le_iInf fun J => z J.1 J.2))

end SteinbergRankThree.Separation.Coords
