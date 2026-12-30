import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.HeightIndependence
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Factor
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Powers FarHeightComposite
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open Grand.Volume (Exact Rep)
open scoped Pointwise Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 𝓖' : Setting L n} {δ : ℝ}

theorem agrees_of_gap {a ψ} (h : ∀ s ∈ 𝓖.sights, s.Agrees atTop (fun i => matrixClass (a i)) (ψ : Exponent n)) : 𝓖.isUnits.Agrees ψ a :=
  forall_heights.2 fun s m => (s.agree_of_gap (ψ := fun _ => ψ) (h s m) (𝓖.agrees m ψ)).comp (f := id) Nat.hyperfilter_le_atTop

theorem exists_both (le : 𝓖.sights ⊆ 𝓖'.sights) (p : 0 < δ) : ∃ W, ∃ v > 0, ∃ v' > 0, (∀ Λ ≥ 0, 𝓖.stable.hull W Λ = min v Λ) ∧ (∀ Λ ≥ 0, 𝓖'.stable.hull W Λ = min v' Λ) ∧
    (heights 𝓖'.sights).Within late W 1 δ ∧ (heights 𝓖'.sights).Bounded late W ∧ ∃ V : ℕ → Finset _, (∀ i, Rep (Sht.consts _ n) (W i) (V i)) ∧ 1 ≤ V := by
  have q := (isPolytope_cube 𝓖.edge).add (isPolytope_cube 𝓖'.edge)
  have z := add_nonneg (cube_nonneg 𝓖.edge) (cube_nonneg 𝓖'.edge)
  obtain ⟨s, o, e⟩ := Volume.exists_digits q z
  have (ψ : s) : ∃ a, 𝓖.isUnits.Agrees ψ.1 a ∧ 𝓖'.isUnits.Agrees ψ.1 a ∧ (ψ.1 = 0 → a = 1) := by
    by_cases e : ψ.1 = 0
    exacts [⟨1, e ▸ 𝓖.isUnits.agrees_one, e ▸ 𝓖'.isUnits.agrees_one, fun _ => rfl⟩,
      ⟨_, agrees_of_gap fun s m => by simpa using 𝓖'.agrees (le m) ψ.1, 𝓖'.isUnits.agrees_rep ψ.1, (absurd · e)⟩]
  choose a left right one using this
  have : Nonempty s := ⟨0, o⟩
  choose X r using fun i => exists_spans 𝓖.stable.rich fun b => (a b i).1
  obtain ⟨l, ⟨x, -⟩, y, w⟩ := ((fills_push 𝓖.isUnits 𝓖.stable (.id _) q z e left (one ⟨0, o⟩ rfl) r).and (fills_push 𝓖'.isUnits 𝓖'.stable (.id _) q z e right (one ⟨0, o⟩ rfl) r)).exists
  obtain ⟨b, b0, small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (w.eventually_flow 𝓖'.stable.scales one_pos p)
  obtain ⟨t, t0, lt⟩ := exists_pos_rat_lt (Set.mem_Ioi.1 b0)
  have big (𝓗 : Setting L n) (l : Lower.cube 𝓗.edge ≤ Lower.cube 𝓖.edge + Lower.cube 𝓖'.edge) : 0 < Volume.vol 𝓗.numbers ((t : ℝ) • (Lower.cube 𝓖.edge + Lower.cube 𝓖'.edge)) := by
    rw [Vol.vol_smul _ q]; exact mul_pos (by positivity) ((one_pos.trans_eq 𝓗.vol_cube.symm).trans_le (Lower.vol_mono _ (isPolytope_cube _) q l))
  replace x := x.flow t0; replace y := y.flow t0
  rw [← Volume.points_smul t0] at x y
  exact ⟨_, _, big 𝓖 (le_add_of_nonneg_right (cube_nonneg _)), _, big 𝓖' (le_add_of_nonneg_left (cube_nonneg _)), fun _ => x.hull_eq (q.ratCast_smul t0.le),
    fun _ => y.hull_eq (q.ratCast_smul t0.le), small ⟨Rat.cast_pos.2 t0, lt⟩, w.flow 𝓖'.stable.scales (Rat.cast_pos.2 t0), y.holds.imp fun _ h => ⟨h.1, h.2.1⟩⟩

set_option maxHeartbeats 800000 in
theorem exists_covers (le : 𝓖.sights ⊆ 𝓖'.sights) (p : 0 < δ) : ∃ η > 0, ∀ X : Sys (Sht (matrices L) n), X.Over (Sht.consts _ n) ⊤ → (heights 𝓖.sights).tilt X 1 ≤ η →
    ∃ Y : Sys (Sht (matrices L) n), (Y.Over (Sht.consts _ n) ⊤ ∧ (heights 𝓖'.sights).tilt Y 1 ≤ δ) ∧
      ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Laurent.Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding (Sht (matrices L) n) Ω},
        (∀ {ι : Type} [Finite ι] {A : Lin.Sub _ ι}, Sht.consts _ n A → k (σ A)) → Sys.Covers k δ (sysMap σ Y) (sysMap σ X) := by
  obtain ⟨W, v, v0, v', v1, e, e', w, bdd, V, r, o⟩ := exists_both le (div_pos p three_pos)
  obtain ⟨θ, t, move⟩ := 𝓖'.factor.exists_precision p
  refine (exists_hull_le (η := min (θ / 5) 1) 𝓖.stable 𝓖'.stable (heights_mono le) w.systems v0 v1 e e' (by positivity) (min_le_right ..)).imp fun η => .imp_right fun few X x small => ?_
  obtain ⟨Q, A, q, rep, one⟩ := Volume.exists_rep x
  have xq := x.mul q.top
  have : (heights 𝓖.sights).tilt Q 1 = 0 := Finset.sum_eq_zero fun h _ => Q.sys_source ▸ h.tilt_const q.source q.kernel zero_le_one
  replace few := few (fun _ => X * Q) (.of_forall fun _ => ⟨xq, by linarith [(heights 𝓖.sights).tilt_mul_le_two x q.top zero_le_one]⟩) fun s z => by
    filter_upwards [tendsto_two_zpow.eventually ((Sizes.eventually_tilt_flow 𝓖'.stable.scales xq (div_pos z three_pos)).and
      (bdd.eventually_flow 𝓖'.stable.scales one_pos (div_pos z three_pos)))] with a h
    rw [Scaling.dyadic_mul]; exact (Sizes.Within.mul (.of_forall fun _ => ⟨Scaling.over_flow _ _ xq, h.1⟩) h.2 zero_le_one).mono (by linarith)
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul (fun _ => A) V
  have one' := Volume.one_le_copy (Z := fun _ : ℕ => A) (fun _ => Finset.one_subset.2 one) g
  have mult : (Volume.counter 𝓖'.stable).HasMult V v' := fun Λ z => (Volume.tail_eq _ r o z).trans (e' Λ z.le)
  obtain ⟨Z, ⟨P, r', o', neg⟩, apt, frac⟩ := move _ V V v' v' mult mult v1 o a a (by
    rw [sup_eq_left.2 ((Volume.le_mul_of_one one' V).trans a.commute.eq.ge), ← two_mul]
    refine ((Volume.tail_eq 𝓖'.stable (X := (fun _ => X * Q) * W) (fun i => (rep.copy (g i)).mul (r i) (a.1 i)) (one'.trans (Volume.le_mul_of_one o _)) (by positivity)).trans_le few).trans_lt ?_
    grw [min_le_left]; linarith [mul_pos t v1]) V
  obtain ⟨i, frac, tiny⟩ := (frac.and ((w.mul (neg _ (div_pos p three_pos)) zero_le_one).mono (s' := δ) (by linarith))).exists
  refine ⟨_, tiny, fun {Ω _ _ _ k _ σ} c M m Λ z => le_of_eq_of_le ?_ (Vol.covers_of_frac (Frac.emb c frac) (rep_emb c (rep.copy (g i))) (rep_emb c ((r i).mul (r' i) (apt.1 i)))
    (Finset.mem_image.2 ⟨1, Finset.one_subset.1 (one' i), map_one _⟩) (Finset.mem_image.2 ⟨1, Finset.one_subset.1 (o.trans (Volume.le_mul_of_one o' V) i), map_one _⟩) M m Λ z)⟩
  rw [map_mul, mul_right_comm, Sys.hull_mul_const (Exact.rich k) ((over_emb c x).mul m).source (const_emb c q) z]

end FormsAsCovers.Blur.True
