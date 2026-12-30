import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.GenericPoints.TestTransfer

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology CoordinateGeneration

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {F : S.Ground} {F' : S'.Ground} {s s' : Set (Frame Ω G P)} {H : Set G} {A A' : Set P}

theorem CoordinateGeneration.killsAll_hom (f : F.Hom F') {m} {t : Fin m → Test G} {x x' α A B} {M : _ → Frame Ω G P} (r : F.Rational x)
    (k : ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K x ψ) = (f.frame T).K x' ψ) (m : ∀ a, M a ∈ F.frames) (d : ∀ a, Disjoint (M none).sites (M (some a)).sites)
    (w : ∀ i, S.bound * Divisor.peak (α i) ≤ (M none).width ∧ S.bound * (α i).peak ≤ (M (some (.inr i))).width) :
    KillsAll t x α A B M ↔ KillsAll t x' α A B fun a => f.frame (M a) := by
  choose c e using fun i (g : G) => f.map_D_wide (ψ := (α i).about g) (m _) (m _) (d (.inr i)) ⟨F.subset (m _), by simpa using (w i).1⟩
    ⟨F.subset (m _), by simpa using (w i).2⟩
  have s a := F.const_space (m a)
  replace r a := r _ (m a)
  refine (f.emb.le_iff (by in_class) (by in_class)).symm.trans ?_
  simp (disch := (intros; in_class)) only [f.emb.map_pow, f.emb.map_inf, f.emb.map_sup, f.emb.map_finsetInf, f.emb.map_finsetSup, f.emb.map_map,
    f.emb.map_inter, f.emb.map_comap, f.map_space (m _), k _ (m _), e, Scaling.one_app, Kills]

namespace Frame.HasUniformTests

theorem anti (h : HasUniformTests s H A) (l : s' ⊆ s) (a : A' ⊆ A) : HasUniformTests s' H A' := fun W =>
  have ⟨m, t, E, w, C, b, c, h⟩ := h W; ⟨m, t, E, w, C, b, c, fun x k => (h x (a k)).imp fun _ => .imp_right (·.anti l)⟩

theorem copies [IsRich Ω] (h : HasUniformTests s H A) (move : ∀ T ∈ s, ∀ g, T.move g ∈ s) (l : ∀ U ∈ s', ∃ T ∈ s, T.IsCopy U) : HasUniformTests s' H A := fun W =>
  have ⟨m, t, E, w, C, b, c, h⟩ := h W; ⟨m, t, E, w, C, b, c, fun x k => (h x k).imp fun _ => .imp_right (·.copies move l)⟩

theorem full [IsRich Ω] (h : HasUniformTests S.frames H A) : HasUniformTests S.full.frames H A := h.copies (fun _ => S.move_mem) fun _ => id

theorem map (h : HasUniformTests s H A) (j : SitedFieldEmbedding Ω Ω') : HasUniformTests ((·.map j) '' s) H A := fun W => by
  obtain ⟨m, t, E, w, C, b, c, h⟩ := h W
  refine ⟨m, t, E, w, C, b, c, fun x k => (h x k).imp fun _ => .imp_right fun h => isolates_iff.2 fun s p M f d w w₀ => ?_⟩
  choose L k r using f
  obtain rfl := funext r
  simpa [Kills, D_map] using j.mono (isolates_iff.1 h s p L k d w w₀)

protected theorem ext (h : HasUniformTests S.frames H A) (e : S.Ext S') : HasUniformTests (e.frame '' S.frames) H (e.pt '' A) := fun W => by
  obtain ⟨m, t, E, w, C, b, c, h⟩ := h W
  refine ⟨m, t, E, w, C, b, c, Set.forall_mem_image.2 fun x k => (h x k).imp fun _ => .imp_right fun h => isolates_iff.2 fun s p M f d w w₀ => ?_⟩
  choose L k r using f
  obtain rfl := funext r
  simp only [e.sites_eq (k _), e.width_eq (k _)] at d w w₀
  exact e.pt.map_smul .. ▸ (isolates_iff.1 h s p L k d w w₀).ext e k fun _ => d nofun

theorem wide (h : HasUniformTests s H A) (b : ℝ) (W) : ∃ (m : ℕ) (t : Fin m → Test G) (E : Profile G) (w : ℝ) (C : Set G), (∀ i, (t i).IsLarge H W) ∧ IsCompact C ∧
    (∀ c > (0 : ℝ), ∀ i, b * (c • (t i).profile).peak ≤ c * w ∧ b * (c • (t i).profile).peak ≤ c * (t i).width) ∧
      ∀ x ∈ A, ∃ g ∈ C, Isolates t s (g • x) E 0 w := by
  obtain ⟨m, t, E, w, C, l, c, h⟩ := h fun α δ => max (W α δ) (b * α.peak)
  obtain ⟨w', k⟩ := Finite.exists_le fun i => b * (t i).profile.peak
  choose δ p a n using fun i => (l i).dense
  refine ⟨m, t, E, max w w', C, fun i => { l i with dense := ⟨_, p i, le_of_max_le_left (a i), n i⟩ }, c, fun c p i => ?_,
    fun x k => (h x k).imp fun _ => .imp_right fun h s p _ _ _ c l => h s p _ _ _ c (le_trans (by gcongr; simp) l)⟩
  simp [p, p.le, mul_left_comm b, k i, le_of_max_le_right (a i)]

variable {Q : Type} [MulAction G Q] {cm : Q →[G] P} {cm' : Q →[G] P'} (f : F.Hom F') (r : ∀ y, F.Rational (cm y))
  (k : ∀ y, ∀ T ∈ F.frames, ∀ ψ, f.emb (T.K (cm y) ψ) = (f.frame T).K (cm' y) ψ)
include r k

theorem hom (h : HasUniformTests F.frames H (Set.range cm)) : HasUniformTests (f.frame '' F.frames) H (Set.range cm') := fun W => by
  obtain ⟨m, t, E, w, C, b, c, l, h⟩ := h.wide S.bound W
  refine ⟨m, t, E, w, C, b, c, Set.forall_mem_range.2 fun y => (h _ ⟨y, rfl⟩).imp fun _ => .imp_right fun h => isolates_iff.2 fun s p M m d w w₀ => ?_⟩
  choose L m e using m
  obtain rfl := funext e
  simp only [f.sites_eq (m _), f.width_eq (m _), Scaling.one_scale, one_mul] at d w w₀
  rw [← map_smul] at h ⊢
  exact (killsAll_hom f (r _) (k _) m (fun _ => d nofun) fun i => ⟨(l s p i).1.trans w₀, (l s p i).2.trans (w (.inr i)).ge⟩).1 (isolates_iff.1 h s p L m d w w₀)

theorem of_hom (h : HasUniformTests F'.frames H (Set.range cm')) : HasUniformTests F.frames H (Set.range cm) := fun W => by
  obtain ⟨m, t, E, w, C, b, c, l, h⟩ := h.wide S.bound W
  refine ⟨m, t, E, w, C, b, c, Set.forall_mem_range.2 fun y => (h _ ⟨y, rfl⟩).imp fun _ => .imp_right fun h => isolates_iff.2 fun s p M m d w w₀ => ?_⟩
  rw [← map_smul] at h ⊢
  refine (killsAll_hom f (r _) (k _) m (fun _ => d nofun) fun i => ⟨(l s p i).1.trans w₀, (l s p i).2.trans (w (.inr i)).ge⟩).2
    (isolates_iff.1 h s p _ (fun a => f.mem (m a)) ?_ ?_ ?_) <;> simpa only [f.sites_eq (m _), f.width_eq (m _), Scaling.one_scale, one_mul]

end Frame.HasUniformTests
end SteinbergRankThree
