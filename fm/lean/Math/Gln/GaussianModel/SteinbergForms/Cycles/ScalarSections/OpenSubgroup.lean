import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.MinimalCohomology
import Gln.GaussianModel.SteinbergForms.Model.Restriction.Variety

noncomputable section

namespace SteinbergForms.OpenHom

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Frame Scalar

variable {H G : DimGroup} (f : OpenHom H G) {Ω : Lin} [Tensor Ω] {P V E I : Type} [MulAction G P] {S : Frames Ω G P} {T : V → Frame Ω G P}

theorem small_push {ψ} (s : (f.frames S).Small ψ) : S.Small (f.push ψ) := let ⟨g, h, k⟩ := s; ⟨f g, f h, by simpa using k⟩

theorem of_family {U : V → _} (h : (f.frames S).IsFamily U) : ∃ T : V → _, (fun v => f.frame (T v)) = U ∧ S.IsFamily T := by
  choose T m e using h.mem
  obtain rfl := funext e
  exact ⟨T, rfl, ⟨m, h.sites⟩⟩

theorem exists_shape (X : Shape G) {O} (l : X.hi.supp ⊆ f '' O) : ∃ Y : Shape H, Y.hi.supp ⊆ O ∧ ∀ m, f.push (Y.γ m) = X.γ m ∧ f.push (Y.α m) = X.α m := by
  have e {ψ} (k : ψ ≤ X.hi) : f.push (f.pull ψ) = ψ := f.push_pull fun _ _ m => (l (Cell.mem_supp (k m))).imp fun _ => And.right
  have γ (m) := (X.inside m).le.trans (X.le_hi m)
  have mono {ψ φ} (k : ψ ≤ φ) : f.pull ψ ≤ f.pull φ := fun _ m => f.mem_pull.2 (k (f.mem_pull.1 m))
  refine ⟨⟨f.pull X.lo, f.pull X.hi, (f.pull <| X.γ ·), (f.pull <| X.α ·), fun z => X.ne_zero (by rw [← e ((X.lo_le 0).trans (γ 0)), z, push_zero]),
    by rw [← f.peak_push, e le_rfl]; exact X.peak_le, (mono <| X.lo_le ·), fun m => (X.inside m).imp fun δ => .imp_right fun k => (mono k).trans fun ⟨_, _⟩ => by simp,
    (mono <| X.le_hi ·), fun m j r ⟨u, a⟩ k => f.apply_mem_push.1 ?_⟩, ?_, fun m => ⟨e (γ m), e (X.le_hi m)⟩⟩
  · rw [← f.apply_mem_push] at k; simp only [push_sub, push_smul, e (γ m)] at k ⊢; exact X.sub_le m j r k
  · rwa [← e le_rfl, supp_push, Set.image_subset_image_iff f.isOpenEmbedding.injective] at l

variable [Fintype E] {F : Twigs H V E I}

theorem of_wide {F : Forest H V E} {U} (h : F.Wide (f.frames S) U) :
    ∃ T : V → _, (fun v => f.frame (T v)) = U ∧ ({ F with cell := (f.push <| F.cell ·) } : Forest G V E).Wide S T := by
  obtain ⟨T, rfl, k⟩ := f.of_family h.1
  exact ⟨T, rfl, ⟨k, fun e => f.small_push (h.small e), by simpa [Forest.load] using h.wide⟩⟩

theorem of_colouredForest {U η t} (h : F.Fits (f.frames S) U η t) : ∃ T : V → _, (fun v => f.frame (T v)) = U ∧ (F.withCells (f.push <| F.cell ·)).Fits S T η t := by
  obtain ⟨T, rfl, k⟩ := f.of_wide h.1
  exact ⟨T, rfl, ⟨k, by simpa using h.width_le, by simpa using @h.supp, by simpa using @h.peak_le⟩⟩

variable [Fintype V]

omit [Fintype E] in
theorem unit_push (t) : (F.withCells (f.push <| F.cell ·)).unit T t = F.unit (f.frame <| T ·) t := by simp [Twigs.unit, DimGroup.vol, f.m_eq]

variable [Complete Ω]

theorem cohLe [Fintype I] [LinearOrder I] {ρ p c t} (h : (F.withCells (f.push <| F.cell ·)).CohLe T ρ p (c * (F.withCells (f.push <| F.cell ·)).unit T t)) :
    F.CohLe (f.frame <| T ·) ρ p (c * F.unit (f.frame <| T ·) t) := fun ε e => let ⟨x, a, b⟩ := h ε e
  ⟨{ x with rk_sub i := (x.rk_sub i).trans (by simp [Twigs.jets]) }, a, by
    rw [← unit_push]; unfold Twigs.coh Twigs.rel; simp only [Forest.diag, frame_D]; exact b⟩

theorem scalars (s : S.Scalars) : (f.frames S).Scalars where
  torsionFree := s.torsionFree
  distrib h a b := by
    obtain ⟨T, rfl, w⟩ := f.of_wide h
    simpa only [Forest.monomial, Forest.diag, frame_D, Pi.sup_apply, push_sup] using! s.distrib w (fun x e => f.push_mono (a x e)) fun x e => f.push_mono (b x e)
  slide h a b w v m := by
    obtain ⟨T, rfl, k⟩ := f.of_family h
    simpa using s.slide k (f.small_push a) (f.small_push b) (by simpa using w) (by simpa using v) (f.margin_push m)
  mul_le {_ _ _ ψ _ _} h a b c w l m := by
    obtain ⟨T, rfl, k⟩ := f.of_family h
    simp only [frame_D]
    refine s.mul_le k (f.small_push a) (f.small_push b) (f.small_push c) (by simpa using w) (f.push_mono l) ?_
    simp only [← push_sub, mem_push]
    rintro _ _ _ _ _ _ ⟨u, x, rfl⟩ ⟨v, y, rfl⟩ ⟨w, z, rfl⟩
    exact ⟨_, m _ _ _ _ _ _ x y z, by simp⟩
  regular n ε e := (s.regular n ε e).mono fun η k V E I _ _ _ _ F U t a b g => by
    obtain ⟨T, rfl, h⟩ := f.of_colouredForest g
    exact f.cohLe (k _ _ _ _ _ _ a b h)
  positive n v z ε e := (s.positive n v z ε e).mono fun η k V E I _ _ _ _ _ F U t o b δ cV g star all one l d narrow thick sum => by
    obtain ⟨T, rfl, h⟩ := f.of_colouredForest g
    refine f.cohLe ?_
    simpa only [DimGroup.loss, DimGroup.gens, DimGroup.vol, f.m_eq, area_push] using
      k _ _ _ _ _ _ o b δ cV h (by simpa using star) all one l d (by simpa [Twigs.width] using narrow) (by simpa using thick) (by simpa [Twigs.width] using sum)
  negative n c l := (s.negative n c (by simpa [DimGroup.far, f.m_eq] using l)).imp fun C k ε e => (k ε e).mono fun m k => k.mono
    fun η k V E _ _ F U t o cV g top star fan j => by
      obtain ⟨T, rfl, h⟩ := f.of_colouredForest g
      exact f.m_eq ▸ f.cohLe (k _ _ _ _ _ o cV h top star (by simpa using fan) j)
  skoda O o := by
    obtain ⟨X, l, k⟩ := s.skoda (f '' O) (by simpa using f.isOpenEmbedding.isOpenMap.image_mem_nhds o)
    obtain ⟨Y, l, eq⟩ := f.exists_shape X l
    refine ⟨Y, l, fun I _ _ n ε e => (k I n ε e).mono fun m k => ((f.isOpenEmbedding.continuous.tendsto' 1 1 (map_one _)).image_smallSets.eventually k).mono
      fun W k => k.mono fun η k V E _ _ F D U τ a b cV g d le hi j lt δ p => ?_⟩
    obtain ⟨T, rfl, h⟩ := f.of_colouredForest g
    obtain ⟨x, fresh, le⟩ := k V E _ D T τ a b cV h ⟨d.pos, d.ne, by simpa [Forest.load] using @d.root, fun m => f.supp_push _ ▸ Set.image_mono (d.supp m), d.pair,
      by simpa using @d.wide⟩ le hi j lt δ p
    refine ⟨{ x with le i := (x.le i).trans_eq ?_, rk_sub i := (x.rk_sub i).trans (by simp [Twigs.jets]) }, fresh, ?_⟩
    · simp only [Marks.range, frame_D, push_smul, push_scale, eq]; rfl
    · rw [← unit_push]; simp only [Marks.coh, Marks.power, Twigs.rel, Forest.diag, frame_D, push_smul, push_scale, eq]; exact le

end SteinbergForms.OpenHom
