import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.SystemDegree
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Bezout
import Gln.GaussianModel.RankTwo.Leaf.Tube.Product

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Integers.Orbits Leaf
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale}

section
variable {F : Lin} [Tensor F]

theorem Leaf.Marked.integral_share {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (X : Marked 𝓛) {Y : F.Sub Unit} (o : On 𝒜.sitesᶜ Y) (g) (m : ℕ) (z : 𝒜.zeros m 0 m = ⊥) :
    ∃ s, Tendsto (fun z => exc Y (X.fn g z)) generic (𝓝 s) ∧ ∫ θ, |exc (Y.right (Fin m)) (X.jets g m θ) - m * s| ≤ X.size := by
  have h : 𝓛.Jets X.size (fun z => Y ⊔ X.fn g z) fun m θ => Y.right (Fin m) ⊔ X.jets g m θ := zero_add X.size ▸ Tube.jets_sup (𝓛.jets_const o) (X.isJets g)
  refine ⟨_, (𝓛.tendsto_rank (𝓛.jets_size h)).sub (𝓛.tendsto_rank (𝓛.jets_size (X.isJets g))), le_of_eq_of_le ?_ (𝓛.jets_rank h m m (by simp))⟩
  refine congrArg _ (funext fun θ => (abs_sub_comm ..).trans (congrArg _ ?_))
  have f := X.corank_fn g ▸ X.free g m θ m (by simp)
  simp only [Line.jetRank, z, show (⊥ : F.Sub (Fin m)).left Unit = ⊥ from rk_eq_zero.1 (by simp), sup_bot_eq, excess_of_ge₂ le_top, Leaf.corank] at f ⊢
  simp only [exc, Nat.card_unique, Nat.cast_one]; linarith

theorem Integers.Orbits.Cover.IsSurface.nearly [Complete F] [IsRich F] {𝒜 : Polys τ F} {Z : Cover 𝒜 Qbar} {A J r b S} (h : Z.IsSurface A J r b S) (s : Z.Standard) {N} (m : Z.Moves N)
    {g} {v : ℕ} {ξ c n M : ℝ} (v0 : 0 < v) (ξ0 : 0 < ξ) (k : Z.Bezout (fun θ => A (g * slide θ)) (fun _ => (⊤ : F.Sub (Fin v))) (v / ξ) c)
    (l : c + M * ξ ≤ r g * (v + n)) : (s.leaf m).Nearly ((h.marked s m).fn g) n v M := fun b' B (t : Z.Size _ _) f => by
  have := ((h.system g).taylor (-angle g)).1.hasLim
  have few : Z.SectionRankLe (Cover.along A g) v ξ c := fun γ γ0 => by
    filter_upwards [k.fits ξ0 (div_mul_cancel₀ _ ξ0.ne').ge γ0, Cover.eventually_fine v0] with i ⟨Γ, f, r, _⟩ z
    refine ⟨Γ, (f.weaken fun _ _ => inf_le_left).of_near z (h.system g).off (fun _ _ => ((h.system g).taylor _).1.sections.off _) ?_, by simp [corank_eq]; linarith⟩
    filter_upwards [(h.system g).eventually_fnOf (-angle g) Adele.cellSize γ0] with a k θ m using (excess_le_dist₂ ..).trans (k θ (norm_cell m))
  refine bounded_mono (few.bounded_mul s t f v0 ξ0.le M) ?_
  rw [Marked.corank_fn, marked_r, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left l t.corank_nonneg) le_rfl

end

open Points Points.Far in
theorem Points.Far.Chart.nearly {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {P : F.Chart} {𝒜 A B J b S}
    {o : Qbar → F.I → Qbar} {e : P.Agrees 𝒜} {O : F.Origins o} {x : Row ℕ P.low} (a : P.System A B) (pt : ∀ k i, x.pt k i = k * intEmb (F.p i.1).gen / P.c i.1)
    (h : (P.cover e O).IsSurface (fun g a => ValuedField.red (A (F.dir g (o a)))) J (Far.rank A) b S) (s) {N} (m : (P.cover e O).Moves N) {g D} {v : ℕ} {ξ ε c n M M' : ℝ} (v0 : 0 < v) (ξ0 : 0 < ξ)
    (p : 0 < ε) (t : Thin ε D) (fit : mass D + 2 * (v / ξ) ≤ M') (k : ∀ V ∈ Set.Icc (v : ℝ) (v + mass D), P.RankLe A g V M' (Far.rank A g * V + c) ε)
    (l : c + M * ξ ≤ Far.rank A g * n + ∫ θ in Adele.cell 1, x.torsion (fun k => A (F.fixed (g * slide θ) k)) D (Far.rank A g)) :
    (Cover.Standard.leaf s m).Nearly ((h.marked s m).fn g) n v M :=
  h.nearly s m v0 ξ0 (Chart.bezout_torsion e O a pt p t fit k) (by linarith)

end RankTwoForms
