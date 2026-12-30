import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.KernelIntersection
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.BezoutBound

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] [Complete F] [IsRich F] {𝒜 : Polys τ F} {Z : Cover 𝒜 Qbar} {A B : Pt → F.Sub Unit} {b c ξ : ℝ} {v : ℕ}

theorem bounded_mono {c' M} (h : (lineOf 𝒜).Bounded A v M c) (l : c ≤ c') : (lineOf 𝒜).Bounded A v M c' := fun η p => by
  simpa only [show c + (c' - c + η) = c' + η by ring] using h (c' - c + η) (by linarith)

theorem bounded_zero {M} (p : 0 ≤ c) : (lineOf 𝒜).Bounded A 0 M c := fun η q => .of_forall fun _ => .of_forall fun _ => ⟨∅, fun _ _ _ _ _ _ _ => by
  have (X Y : F.Sub (Fin 0)) : exc X Y = 0 := excess_eq_zero₂.2 fun x _ => Subsingleton.elim 0 x ▸ zero_mem Y
  simp [this]; positivity⟩

omit [Complete F] [IsRich F] in
theorem Size.corank_nonneg (h : Z.Size b A) : 0 ≤ Leaf.corank A := sub_nonneg.2 (le_of_tendsto' h.tendsto fun _ => rk_le_one _)

theorem SectionRankLe.bounded_mul (h : Z.SectionRankLe A v ξ c) (s : Z.Standard) [HasLim A] (k : Z.Size b B) (f : (lineOf 𝒜).Factors A B) (v0 : 0 < v) (ξ0 : 0 ≤ ξ) (M) :
    (lineOf 𝒜).Bounded (fun z => A z ⊔ B z) v M (Leaf.corank B * (c + M * ξ) + b) := by
  obtain ⟨S, T, d, j, a, b⟩ := f
  have := k.1
  have ⟨j, j'⟩ := Set.disjoint_union_right.1 j
  obtain ⟨⟨S', l, cS, a'⟩, T', l', cT, b'⟩ := And.intro (exists_sites A a) (exists_sites B b)
  exact bounded_mono ((h.mul (k.sections fun z => On.compl (b z) j') v0 cS cT (Set.disjoint_union_left.2 ⟨j'.mono_right l', d.mono l l'⟩) a' b').bounded s
    (fun z => Class.sup _ (On.compl (a z) j) (On.compl (b z) j')) v0 (mul_nonneg k.corank_nonneg ξ0) M) (le_of_eq (by ring))

variable (Z) in
structure Moves (N : SubField F) : Prop where
  tiny {θ : Angle} : θ ≠ 0 → ∃ S : ℕ → Pt → F.Sub Unit, (∀ k : ℕ, ∃ J, Z.Taylor ((k + 1 : ℝ)⁻¹ / 4) (S k) J ∧ (∀ z, N (S k z)) ∧ ∀ m θ, N (J m θ)) ∧
    (∀ η > 0, ∃ δ > 0, ∀ k, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ δ → dist (S k (z + (θ, 0))) (S k z) ≤ η) ∧
    ∃ δ > 0, ∀ k, ∀ᶠ z in generic, δ ≤ dist (S k (z + (θ, 0))) (S k z)
  apart {ρ} : 0 < ρ → ∃ δ > 0, ∃ n : ℕ, ∀ η > 0, ∃ a > (0 : ℚ), ∃ (A : Fin n → Pt → F.Sub Unit) (Y : Fin n → Angle → F.Sub Unit),
    (∀ k, Continuous (Y k) ∧ (∀ s, On 𝒜.sitesᶜ (Y k s)) ∧ (∀ s, N (Y k s)) ∧ ∃ b J, Z.Taylor (b / 4) (A k) J ∧ (∀ z, N (A k z)) ∧ (∀ m θ, N (J m θ)) ∧
      ∀ᶠ m : ℕ in atTop, ∫ s, exc ((Y k s).right (Fin m)) (J m s ⊔ (𝒜.kernel (Fin m) m 0 a).left Unit) ≤ η * a) ∧
    ∀ φ, ρ ≤ ‖φ‖ → δ ≤ ∑ k, ((∫ s, rk (Y k s ⊔ Y k (s + φ))) - Leaf.rank (A k))

omit [Complete F] [IsRich F] in
theorem Taylor.size_of_quarter {ι : Type} [Finite ι] {A J} (h : Z.Taylor (ι := ι) (b / 4) A J) : Z.Size b A := (h.mono (by linarith [h.sections.nonneg])).size

variable (s : Z.Standard) {N : SubField F} (m : Z.Moves N)

def Standard.functions : Functions (lineOf 𝒜) where
  Size := Z.Size
  nonneg h := h.2.elim fun _ => Sections.nonneg
  mono h l := ⟨h.1, h.2.imp fun _ h => h.mono l⟩
  const := .const
  inf := .inf
  map := .map
  comap := .comap
  perm := .perm
  affine := .affine s
  poly v _ p := ⟨_, .poly s v p.le⟩
  hasLim := And.left
  tendsto_rank := Size.tendsto
  continuous h η p := ((h.steady η p).and self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2, eventually_most.2 (h.1.mono fun a h θ φ l => by simpa using h (θ + φ) θ (by simpa))⟩
  bounded {b b' A B} h k f v M := by
    obtain rfl | p := v.eq_zero_or_pos
    · exact bounded_zero (add_nonneg (mul_nonneg k.corank_nonneg (by simpa using h.2.choose_spec.nonneg)) k.2.choose_spec.nonneg)
    have := h.1; have ⟨_, _, _, j, o, _⟩ := f
    simpa using ((h.sections fun z => On.compl (On.inl (o z)) j).sectionRankLe_of_sections p).bounded_mul s k f p le_rfl M
  tiny n := (m.tiny n).imp fun _ h => ⟨fun k => (h.1 k).elim fun _ h => h.1.size_of_quarter, h.2⟩

def Standard.leaf : RankTwoForms.Leaf (lineOf 𝒜) where
  toFunctions := s.functions m
  Jets b := Z.Taylor (b / 4)
  jets_size := Taylor.size_of_quarter
  jets_mono h l := h.mono (by linarith)
  jets_off h := h.sections.off
  jets_const o := (Taylor.const o).mono (by simp)
  jets_inf h k := (h.inf k).mono (add_div ..).ge
  jets_map := .map
  jets_comap := .comap
  jets_perm e h := h.perm e
  jets_rotate φ h := by simpa only [Prod.add_def, add_zero] using h.rotate φ
  jets_continuous h := h.continuous
  jets_stable h l α _ θ x n := by simpa using h.stable l (.root (.adm α)) θ x n
  jets_rank h m _ n := (h.integral_abs m n).trans_eq (by ring)
  jets_share {η} p := ⟨((η / 8) ^ 2) ^ 2, by positivity, 2 / η, fun h m =>
    (h.share (γ := η / 8) s (by positivity) m).mono fun _ h Γ f => (h Γ f).trans_eq (by ring)⟩
  jets_mul h k f f' e up m θ _ := h.free_sup k f f' (by rw [Nat.card_unique, Nat.cast_one]; exact e) up m θ
  jets_tiny n := (m.tiny n).imp fun _ h => ⟨fun k => (h.1 k).imp fun _ => And.left, h.2⟩
  apart p := (m.apart p).imp fun _ => .imp_right <| .imp fun _ h η p => (h η p).imp fun _ ⟨a, A, Y, h, l⟩ => ⟨a, A, Y, fun k =>
    have ⟨c, o, _, b, J, t, _, _, e⟩ := h k; ⟨c, o, b, J, t, e⟩, l⟩

end RankTwoForms.Integers.Orbits.Cover
