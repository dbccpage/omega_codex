import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Theta.GeneralProjector

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Rim)
open Stokes (gauss)
open Limit (Common Levels)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureTheory.MeasureSpace G] {L : Setting K (m + 1) Γ G} {θ α κ β ε ρ N t : ℝ} {Q : Problem K (m + 1) G} {𝒰 : Ultrafilter I} [grows : Unbounded (𝒰 : Filter I)]
  {V : ValuedPow 𝒰 1 K} [IsScaled V] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]

theorem len_out_le {y z : Bop K} {X} (d : Deep 0 z) (l : z.val.range ≤ X) (θ) : len y.lattice (lat X ⊔ ball θ) ≤ (y - z).len θ := by
  have k : z.lattice ≤ lat X ⊔ ball θ := le_sup_of_le_left (le_inf ((le_sub_span _).trans (sub.mono (z.span_lattice.trans_le l))) (Bop.deep_iff.1 d))
  have a := (y - z).lattice_within_ball θ; have b := z.lattice_within_ball θ
  refine (len_mono_left (show y.lattice ≤ (y - z).lattice ⊔ z.lattice by simpa using Bop.lattice_add_le (y - z) z) _).trans ?_
  rw [len_sup_eq _ _ _, len_of_le k, add_zero]; exact len_mono_right _ (le_sup_of_le_right le_sup_right) a

theorem Problem.pins {C : Common L} {out : I → O} (Z : Levels C 𝒰 out) {v : Bop K} {A} (fills : Q.Fills univ α κ) (pN : 0 ≤ N) (pβ : 0 ≤ β) (e : 0 < ε) (d : Deep 0 v)
    (h : ∀ᶠ x in (Z.stages.mean (1, 0)).ae, ∀ W, Leaf.Bounded W → (∀ᶠ i in 𝒰, (x i).2 ∈ W) →
      ∃ π, IsProj π ∧ (π.rank ≤ α + ε ∧ Q.Pinned V N κ β ε x π) ∧ (limitBoundedOperator V (fun _ => v) * π).val.range ≤ A x) (l : 6 * ε ≤ ρ) :
    Q.Pins N κ β Z V (Z.stages.mean (1, 0)) v A ρ := by
  obtain ⟨W, bd, sub⟩ := Typical.exists_bounded Z (1, 0)
  have mem := sub.mono fun i h j => h j (((Z.level i).list (1, 0)).point_mem j).2
  have : Nonempty {π : Bop V.K // IsProj π} := ⟨1, .one⟩
  replace h : ∀ᶠ j in (Weight.ulim 𝒰 fun i => (Z.level i).mass (1, 0)).ae, _ := eventually_map.1 h
  obtain ⟨π, h⟩ := (h.mono fun j h => Subtype.exists'.1 ((h W bd (mem.mono fun _ h => h _)).imp fun _ => exists_prop.2)).choice
  refine (eventually_mean (pt := fun i => ((Z.level i).list (1, 0)).point) fills bd mem pN pβ (π · |>.2) (h.mono fun _ => And.left) e).mono fun B k => k.mono ?_
  intro θ k S a c col cheap
  have da (j) := integral_lim V fun i => (col i (Z.point (1, 0) j i)).deep
  have dv := integral_lim V fun _ : I => d
  have eq (j) := limitBoundedOperator_mul V (.const v) (limited_column c fun i => col i (Z.point (1, 0) j i))
  grw [← l, ← k S (fun i j => a i (((Z.level i).list (1, 0)).point j)) c (fun _ _ => col ..) (cheap.mono fun _ h j => h _ ⟨j, rfl⟩)]
  refine Weight.mono_ae (Weight.ulim 𝒰 fun i => (Z.level i).mass (1, 0))
    (f := fun j => len (limitBoundedOperator V fun i => v * a i (Z.point (1, 0) j i)).lattice (lat (A (Z.point (1, 0) j)) ⊔ ball θ)) (h.mono fun j h => ?_)
    (.of_mem (b := θ) fun j => ⟨len_nonneg .., ?_⟩) (.of_mem fun j => len_mem ((π j).2.compl.deep.mul (da j)) θ.cast_nonneg) <;> rw [eq]
  · refine (len_out_le ((dv.mul (θ := 0) (π j).2.deep).mul (da j)) (by rw [Bop.range_mul]; exact (Lin.Map.image_mono _ le_top).trans h.2) θ).trans ?_
    rw [mul_assoc, ← mul_sub, ← one_sub_mul]; exact dv.len_mul_left _
  · exact (len_mono_right _ le_sup_right (Bop.lattice_within_ball _ θ)).trans (len_mem (dv.mul (da j)) θ.cast_nonneg).2

variable {k K₀ : Lin} [Tensor k] [Tensor K₀] {H Δ A : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H}
  {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} {𝒮 : Local.Sections σ A toH mat} {ι : G →* H} {c : Generic (m := m) (H := H) (A := A) k K₀ K} [Complete k] [IsRich k] [Complete K₀]

variable (𝒮 ι c V) in
theorem Generic.converges_value {x : I → G × Pt (m + 1)} {W} (b : Leaf.Bounded W) (h : ∀ᶠ i in 𝒰, (x i).2 ∈ W) :
    𝒮.Converges V (fun i => ι (x i).1 * c.adele) (fun i => Local.tube ((x i).2.translate c.matrix) (Real.exp c.ratio)) (c.value 𝒮 ι V x) := by
  have : Local.Unbounded 𝒰 := ⟨_, tendsto_natCast_atTop_atTop.comp grows.out.choose_spec⟩
  obtain ⟨z, t, e⟩ := Cover.Points.IsTame.exists_eq (𝒱 := 𝒰) ⟨W, b.tame, h⟩
  rw [value, Cover.Points.limit_congr e, Cover.Points.converges_congr e]; exact 𝒮.converges_limit V _ (t.range_translate _) (Real.exp_pos _)

variable (𝒮 ι c L) in
def Generic.GoodOver (r : Rim) : Prop :=
  ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (V : ValuedPow 𝒰 1 K) (_ : IsScaled V), Typical.Mostly L 𝒰 (gauss m) r {x | c.Good 𝒮 ι V x}

variable (L) in
theorem Generic.IsDense.exists_step (h : c.IsDense 𝒮 ι) (cont : Continuous ι) {p : Theta.Pattern k A} {d b} (reg : (p.map c.far).Regular c.family d b) (pb : 0 < b)
    (t0 : 0 < t) (cts : ContinuousAt (fun t => rk ((p.map c.far).step c.family t)) t) (pρ : 0 < ρ) : ∃ β₀ > 0, ∀ β ∈ Ioc 0 β₀, ∀ Z : Set Site, Z.Countable →
      (∀ a, On Zᶜ (p.mark a)) → ∀ N > 0, ∃ Q ∈ Marked.problems K 𝒮 ι c.adele c.matrix (Real.exp c.ratio), ∃ κ ≥ 0, ∃ (v : Fin 2 → Bop K) (α : ℝ), Disjoint Q.sites Z ∧
        Q.Spreads v ∧ Q.Fills univ α κ ∧ rk ((p.map c.far).step c.family t) ≤ 2 * (α + ρ) ∧ (∀ r, c.GoodOver L 𝒮 ι r → Q.Shuts L N κ β r α ρ) ∧
        ∀ {I O} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {C : Common L} {out : I → O} (Z : Levels C 𝒰 out) (V : ValuedPow 𝒰 1 K) [IsScaled V],
          (∀ᶠ x in (Z.stages.mean (1, 0)).ae, c.Good 𝒮 ι V x) → ∀ j, ∀ ε ≥ ρ, Q.Pins N κ β Z V (Z.stages.mean (1, 0)) (v j) (c.step 𝒮 ι V t p) ε := by
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, ρ = 30 * ε := ⟨ρ / 30, by positivity, by ring⟩
  refine (h.exists_pinned reg pb t0 cts cont e).imp fun β₀ => .imp_right fun h β ⟨pβ, lβ⟩ Z cZ oZ N pN => ?_
  obtain ⟨Q, mem, κ, pκ, v, dj, sp, fills, h⟩ := h Z cZ oZ N pN
  have mono {I} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} [IsScaled V] {x π} (h : Q.Pinned V N κ β₀ ε x π) : Q.Pinned V N κ β ε x π := h.imp fun _ h F => by
    filter_upwards [h F, eventually_ge_atTop 0] with θ h p a x y z using h a x y (z.mono fun _ z Λ i => (z Λ i).trans (by gcongr))
  refine ⟨Q, mem, κ, pκ, v, _, dj, sp, fills, by linarith, fun r ⟨I, 𝒰, _, V, _, most⟩ => Problem.shuts (V := V) fills pN.le pβ e (most.mono fun x g W b i => ?_),
    fun Z V _ good j δ l => Problem.pins Z fills pN.le pβ.le e (sp.mem j).1 (good.mono fun x g W b i => ?_) (by linarith)⟩ <;>
    obtain ⟨π, proj, rank, sub, pin⟩ := h V g (c.converges_value V 𝒮 ι b i)
  exacts [⟨π, proj, by linarith, mono pin⟩, ⟨π, proj, ⟨by linarith, mono pin⟩, sub j⟩]

end SteinbergForms.Filling.Chow
