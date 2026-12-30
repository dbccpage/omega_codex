import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Realisation
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.CyclesBoundaries
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.Defs

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Family Picard.Modules.Flat Sheaf

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {α ι β : Type} [Fintype α] [Fintype ι] [Fintype β] {κ ω : ℕ → ℝ}
  {M : ℕ → Ω.Sub Unit} {Y Y' L L' : ℕ → Sys Ω} {f g : Copy V} {F : ℕ → Set Site}

namespace Sheaf.Realised

variable {X : Sheaf V} (r : X.Realised 𝓕 κ ω M)
include r

theorem tendsto : Tendsto (fun n => exc (X.top n) (X.low n ⊔ M n) / (ω n * κ n)) 𝓕.𝒰
    (𝓝 (𝓕.dimOf κ (X.top ⊔ X.low) X.kernel - 𝓕.dimOf κ X.low X.kernel)) :=
  have t : Inside V X.top X.source := ⟨X.const_top, X.le⟩
  ((r.realm.tendsto (t.sup X.inside_low) (r.realm.tight_sup t X.inside_low r.top r.bot)).sub (r.realm.tendsto X.inside_low r.bot)).congr fun n => by
    rw [Pi.sup_apply, excess_sup_eq_add₅, sup_comm]; ring

theorem exists_off (c : ∀ n, (F n).Countable) (d : ∀ n, X.sites n ⊆ (F n)ᶜ) : ∃ M, X.Realised 𝓕 κ ω M ∧ ∀ n, On (F n)ᶜ (M n) := by
  choose π e o using fun n => exists_perm_off_family (c n) (X := ![X.source n, X.kernel n, X.top n, X.low n]) (fun i => On.mono (by
    fin_cases i; exacts [X.on_source n, X.on_kernel n, X.on_top n, Class.inf _ (X.on_source n) (X.on_bot n)]) (d n)) fun _ : Unit => M n
  have h {n} {N A N' A' : Ω.Sub Unit} (a : perm (π n) N = N') (b : perm (π n) A = A') : exc N' A' = exc N A := by subst a b; simp
  refine ⟨fun n => perm (π n) (M n), ⟨r.pos, r.tempered, r.filled, ⟨fun n => V.const.perm_mem _ (r.relations.const n), ?_, ?_⟩, ?_, ?_⟩, (o · ())⟩
  · exact r.relations.null.mono fun n => (h (by simpa using congrArg (· ⊓ perm (π n) (M n)) (e n 0)) (e n 1)).le
  · exact r.relations.corank.mono fun n => sub_le_sub_right (h (e n 0) rfl).le _
  · exact Little.mono r.top fun n => sub_le_sub_left (h (e n 2) rfl).ge _
  · exact Little.mono r.bot fun n => sub_le_sub_left (h (e n 3) rfl).ge _

end Sheaf.Realised

theorem Sheaf.realised_sums {X : ι → Sheaf V} {M : ι → ℕ → Ω.Sub Unit} (p : ∀ n, 0 < κ n) (q : ∀ n, 0 < ω n) (r : ∀ i, (X i).Realised 𝓕 κ ω (M i)) :
    letI M n := Lin.Sub.pi (M · n)
    𝓕.IsTightRealisation κ ω (sources X) (kernels X) M ∧ 𝓕.Tight κ ω (piTopSubspace X) (kernels X) M ∧ 𝓕.Tight κ ω (piLowSubspace X) (kernels X) M :=
  have q : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n := .of_forall fun n => mul_pos (q n) (p n)
  ⟨.pi p q fun i => (r i).realm, Tight.pi p q (fun i => (r i).top) fun i => (r i).tempered.mono (X i).const_top (X i).le,
    Tight.pi p q (fun i => (r i).bot) fun i => (r i).tempered.part (X i).inside_low⟩

namespace Spot

variable {s s' : Spot V α ι β} {K : ℕ → Ω.Sub (β × Unit)}

noncomputable def Real.kernelImageRank {κ'} (r : s.Real 𝓕 κ ω) (r' : s'.Real 𝓕 κ' ω) (t : ℕ → Ω.Map Unit Unit) (n : ℕ) : ℝ :=
  Picard.Modules.Flat.kernelImageRank (s.g n) (s'.p n) (t n) (fun i => (s.X i).top n) (fun b => (s.X₁ b).low n ⊔ r.M₁ b n) (fun a => (s'.X₀ a).top n)
    fun i => (s'.X i).low n ⊔ r'.M i n

theorem Real.kernelImageRank_eq {κ'} (r : s.Real 𝓕 κ ω) (r' : s'.Real 𝓕 κ' ω) (t) : r.kernelImageRank r' t = fun n =>
    exc (((t n).right ι).image (s.cycles (sources s.X₁ ⊓ fun n => .pi (r.M₁ · n)) n)) (s'.boundaries n ⊔ .pi (r'.M · n)) := funext fun n => by
  rw [cycles_inf, Real.kernelImageRank, Picard.Modules.Flat.kernelImageRank, Lin.Sub.pi_sup, Lin.Sub.pi_sup, ← sup_assoc]; rfl

variable (r : s.Real 𝓕 κ ω) (p : ∀ n, 0 < κ n) (q : ∀ n, 0 < ω n)

theorem Real.kernelImageRank_one : r.kernelImageRank r 1 = fun n => exc (s.cycles (sources s.X₁ ⊓ fun n => .pi (r.M₁ · n)) n) (s.boundaries n ⊔ .pi (r.M · n)) := by
  simp [r.kernelImageRank_eq, show Lin.Map.right ι (1 : Ω.Map Unit Unit) = 1 by ext; simp]

include p q

theorem Real.tight : 𝓕.Tight κ ω s.boundaries (kernels s.X) fun n => .pi (r.M · n) :=
  have a := realised_sums p q fun a => (r.realised₀ a).choose_spec; have b := realised_sums p q r.realised
  b.1.tight_sup ((inside_tops_sources _).image (carries s.maps₀)) (inside_lows_sources _) (a.1.tight_image (inside_tops_sources _) b.1 (carries s.maps₀) a.2.1) b.2.2

theorem Real.count_le : 𝓕.Little (ω * κ) fun n =>
    s.count 𝓕 κ * (ω n * κ n) - exc ((s.cycles (sources s.X₁ ⊓ fun n => .pi (r.M₁ · n)) ⊔ s.boundaries) n) (.pi (r.M · n)) := by
  obtain ⟨a, top, -⟩ := realised_sums p q r.realised; obtain ⟨b, -, low⟩ := realised_sums p q r.realised₁
  have c := (carries s.maps₁).graph
  have t := (a.prod b).tight_sup ((inside_tops_sources _).image c) (s.inside_boundaries.prod (inside_lows_sources _)) (a.tight_image (inside_tops_sources _) (a.prod b) c top)
    (Tight.prod (r.tight p q) low (a.part s.inside_boundaries) (b.part (inside_lows_sources _)))
  rw [← graph_eq] at t
  refine (Little.add t (b.exc_le (s.inside_graph.image (Carries.snd (A := ⊥) (B := ⊥))))).mono fun n => ?_
  have e {γ : Type} [Finite γ] (f : Mat _ γ) (X : Ω.Sub (ι × Unit ⊕ β × Unit)) (Y) : exc (X.map f) Y = exc X (Y.comap f) := by
    simpa using excess_image_eq₄ (.ofMat f) X Y
  rw [cycles_inf, Pi.sup_apply, ← fibre_eq, count]; simp only [Lin.Map.image_ofMat, e]
  rw [Lin.Sub.prod, inf_comm (Lin.Sub.comap _ _), excess_inf_eq_add₂]; linarith

theorem Real.acyclic_iff : s.Acyclic 𝓕 κ ↔ 𝓕.Little (ω * κ) (r.kernelImageRank r 1) := by
  have a := (realised_sums p q r.realised).1; have b := (realised_sums p q r.realised₁).1; have k := (b.inside.inf b.constant).const
  rw [acyclic_def, kernelImageRank_one]
  refine ⟨fun h => a.little (s.inside_cycles k) s.inside_boundaries (r.tight p q) ((dimOf_cycles_le a.1 b.1 k b.small .one).trans h), fun h => ?_⟩
  exact sub_nonpos.1 <| Little.nonpos a.weight <| ((h.add (r.count_le p q)).add (a.exc_le s.inside_boundaries)).mono fun n => by
    rw [Pi.sup_apply, excess_sup_eq_add₅, sup_comm (s.boundaries n), Pi.mul_apply]; linarith

include r

theorem Real.exists_cycles (c : ∀ n, (F n).Countable) (d : ∀ n, s.sites n ⊆ (F n)ᶜ) : ∃ K, (∀ n, V.const (K n)) ∧ (∀ n, On (F n)ᶜ (K n)) ∧
    𝓕.Little κ (fun n => exc (K n) (kernels s.X₁ n)) ∧ s.count 𝓕 κ ≤ 𝓕.dimOf κ (s.cycles K ⊔ s.boundaries) (kernels s.X) := by
  choose M m o using fun b => (r.realised₁ b).exists_off c fun n => (s.sites₁ b n).trans (d n)
  have a := (realised_sums p q r.realised).1; have b := (realised_sums p q m).1; have k := (b.inside.inf b.constant).const
  refine ⟨_, k, fun n => Class.inf _ (On.mono (on_sums n s.sites₁).1 (d n)) (Class.pi _ (o · n)), b.small, sub_nonpos.1 (Little.nonpos a.weight ?_)⟩
  exact ((Real.count_le { r with M₁ := M, realised₁ := m } p q).add (a.exc_le ((s.inside_cycles k).sup s.inside_boundaries))).mono fun n => by
    rw [Pi.mul_apply]; linarith

variable {o : g.Off s.sites} (r₁ : (s.mul g o).Real 𝓕 (κ * g.rank) ω) (l : 𝓕.Mild L) (l' : 𝓕.Mild L') (e : 𝓕.Equivalent (L * L') g.sys)
  (h : ∀ η > 0, ∃ q, 𝓕.IsProductOfWidth η q ∧ s.Acyclic 𝓕 κ (L' * q))
include l l' e h

variable (o) in
theorem Real.absorbs {R} (off : g.Off R) (le : ∀ n, s.sites n ⊆ R n) (k : ∀ n, V.const (K n)) (old : ∀ n, On (R n) (K n))
    (z : 𝓕.Little κ fun n => exc (K n) (kernels s.X₁ n)) :
    𝓕.dimOf (κ * g.rank) (fun n => (s.cycles K ⊔ s.boundaries) n ⊓ (g.source n).pow _) (kernels (s.mul g o).X) ≤
      𝓕.dimOf (κ * g.rank) (s.mul g o).boundaries (kernels (s.mul g o).X) := by
  have a := (realised_sums p q r.realised).1.1; have b := (realised_sums p q r.realised₁).1.1
  have c := a.part ((s.inside_cycles k).sup s.inside_boundaries)
  rw [dimOf_mul (N := s.cycles K ⊔ s.boundaries) o off le fun n => Class.sup _ (on_cycles (le n) (old n)) (On.mono (s.on_boundaries n) (le n)),
    boundaries_mul, dimOf_mul o o (fun _ => le_rfl) s.on_boundaries, mul_one, ← c.dimOf_congr e, ← (a.part s.inside_boundaries).dimOf_congr e, mul_comm]
  exact c.fill l' s.inside_boundaries.const le_sup_right (fun η p => (h η p).imp fun q ⟨w, h⟩ =>
    ⟨w, (dimOf_cycles_le a b k z (l'.mul (.of_width w.width))).trans (s.acyclic_def.1 h)⟩) l

theorem Real.kills {t : ℕ → Ω.Map Unit Unit} {o₀ : f.Off s.sites} (null : 𝓕.Null f.sys) (rank : f.rank = g.rank)
    (r₀ : (s.mul f o₀).Real 𝓕 (κ * f.rank) ω)
    (m : ∀ n, V.const (t n).graph ∧ On (s.sites n)ᶜ (t n).graph ∧ (t n).image (f.source n) ≤ g.source n ∧ (t n).image (f.kernel n) ≤ g.kernel n) :
    𝓕.Little (ω * (κ * g.rank)) (r₀.kernelImageRank r₁ t) := by
  choose T sub count own using fun n => On.exists_countable (m n).2.1
  let F n := f.sites n ∪ g.sites n ∪ T n
  have le (n) : s.sites n ⊆ (F n)ᶜ := by have := o.disjoint n; have := o₀.disjoint n; have := sub n; grind
  have off : f.Off (fun n => (F n)ᶜ) ∧ g.Off fun n => (F n)ᶜ := ⟨⟨o₀.pos, by grind⟩, o.pos, by grind⟩
  obtain ⟨K, k, old, z, big⟩ := r.exists_cycles p q (fun n => ((f.countable n).union (g.countable n)).union (count n)) le
  have on (n) : On (F n)ᶜ ((s.cycles K ⊔ s.boundaries) n) := Class.sup _ (on_cycles (le n) (old n)) (On.mono (s.on_boundaries n) (le n))
  have p₀ (n) : 0 < (κ * f.rank) n := mul_pos (p n) (o₀.pos n)
  have a := (realised_sums p₀ q r₀.realised).1.1; have b := (realised_sums p₀ q r₀.realised₁).1; have a₁ := (realised_sums (rank ▸ p₀) q r₁.realised).1
  rw [kernelImageRank_eq]
  have k₀ := (b.inside.inf b.constant).const; have z₀ := b.small
  simp only [← Pi.inf_apply (sources _) fun n => Lin.Sub.pi (r₀.M₁ · n)] at z₀
  generalize (sources (s.mul f o₀).X₁ ⊓ fun n => .pi (r₀.M₁ · n)) = K₀ at k₀ z₀
  let K' n := K₀ n ⊔ K n ⊓ (f.source n).pow _
  have k' (n) : V.const (K' n) := Class.sup _ (k₀ n) (Class.inf _ (k n) (Class.pow _ (f.const n)))
  have few := dimOf_cycles_le a b.1 k' ((z₀.add (g := fun n => exc (K n) (kernels s.X₁ n) * f.rank n) fun ε e =>
    (z ε e).mono fun n h => by simpa [mul_assoc] using mul_le_mul_of_nonneg_right h (o₀.pos n).le).mono fun n => by
      grw [← Dims.excess_pow_le_mul (old n) (On.mono (on_sums n s.sites₁).2.1 (le n)) (off.1.on n).1 (off.1.on n).2, ← kernels_mul]; exact excess_sup_le₂ ..) .one
  grw [count_mul, mul_one, count_congr (realised_sums p q r.realised).1.1 (realised_sums p q r.realised₁).1.1 null.equivalent, big,
    ← ((realised_sums p q r.realised).1.part ((s.inside_cycles k).sup s.inside_boundaries)).dimOf_congr null.equivalent, ← mul_one f.sys,
    ← dimOf_mul o₀ off.1 le on] at few
  have pow {n P P'} (l : (t n).image P ≤ P') : ((t n).right ι).image (P.pow _) ≤ P'.pow _ := by simp [pow_eq_pi, Lin.Map.right, l]
  have fix {n X} (x : On (F n)ᶜ X) : ((t n).right ι).image X ≤ X := image_right_le (On.indep x (own n) (by grind))
  have inf {n X} (x : On (F n)ᶜ X) : ((t n).right ι).image (X ⊓ (f.source n).pow _) ≤ X ⊓ (g.source n).pow _ :=
    ((t n).right ι).gc.monotone_l.map_inf_le .. |>.trans (inf_le_inf (fix x) (pow (m n).2.2.1))
  have c : Carries V (fun n => (t n).right ι) (sources (s.mul f o₀).X) (kernels (s.mul f o₀).X) (sources (s.mul g o).X) (kernels (s.mul g o).X) := by
    refine ⟨fun n => Class.HasMap.right (m n).1, fun n => ?_, fun n => ?_⟩ <;> simp only [mul, sources_mul, kernels_mul, Lin.Map.image_sup]
    exacts [inf (On.mono (on_sums n s.sites_le).1 (le n)), sup_le_sup (fix (On.mono (on_sums n s.sites_le).2.1 (le n))) (pow (m n).2.2.2)]
  have S := ((s.mul f o₀).inside_cycles k').sup (inside_boundaries _); have B := (s.mul g o).inside_boundaries
  have E := (s.inside_cycles k).sup s.inside_boundaries
  have i : Inside V (fun n => (s.cycles K ⊔ s.boundaries) n ⊓ (f.source n).pow _) ((s.mul f o₀).cycles K' ⊔ (s.mul f o₀).boundaries) := by
    refine ⟨fun n => Class.inf _ (E.const n) (Class.pow _ (f.const n)), fun n => ?_⟩
    rw [boundaries_mul, Pi.sup_apply, sup_inf_pow (On.indep_compl (on_cycles (le n) (old n)) (off.1.on n).1) (On.indep_compl (s.on_boundaries n) (o₀.on n).1)]
    exact sup_le_sup_right ((cycles_mul o₀ (le n) (old n) (off.1.on n).1).trans (by unfold cycles; gcongr; exact le_sup_right)) _
  rw [rank] at a few
  have image := a.dimOf_image_sup_le .one a₁.1 c S i B
  have hi := (a₁.mono (N' := fun n => (s.cycles K ⊔ s.boundaries) n ⊓ (g.source n).pow _) (fun n => Class.inf _ (E.const n) (Class.pow _ (g.const n)))
    fun n => (inf_le_inf_right _ (E.le n)).trans (sources_mul ..).ge).dimOf_mono .one (((i.trans S.le).image c).sup B).const fun n =>
      sup_le (inf (on n)) (boundaries_mul o ▸ inf_le_inf_right _ le_sup_right)
  refine (a₁.little (S.image c) B (r₁.tight (rank ▸ p₀) q) (by linarith [r.absorbs p q o l l' e h off.2 le k old z])).mono fun n => ?_
  gcongr; exact le_sup_of_le_left (by unfold cycles; gcongr; exact le_sup_left)

theorem Real.generates [IsEmpty β] : 𝓕.Little (ω * (κ * g.rank)) (r₁.kernelImageRank r₁ 1) := by
  have p₁ (n) : 0 < (κ * g.rank) n := mul_pos (p n) (o.pos n)
  have all (s : Spot V α ι β) (K) : s.cycles K = piTopSubspace s.X := funext fun n => inf_eq_left.2 fun x _ =>
    Lin.Map.mem_preimage.2 (Subsingleton.elim 0 (Lin.Map.matrix (s.g n) x) ▸ zero_mem _)
  rw [kernelImageRank_one, all]
  refine (realised_sums p₁ q r₁.realised).1.little (inside_tops_sources _) (inside_boundaries _) (r₁.tight p₁ q) ?_
  convert r.absorbs p q o l l' e h (K := ⊥) o (fun _ => le_rfl) (fun _ => Class.bot _) (fun _ => Class.bot _)
    ((Little.const (.of_forall p) le_rfl).mono (by simp [exc])) using 2
  funext n
  rw [all, boundaries_mul, Pi.sup_apply (piTopSubspace s.X), sup_inf_pow (On.indep_compl (on_sums n s.sites_le).2.2.1 (o.on n).1)
    (On.indep_compl (s.on_boundaries n) (o.on n).1), ← tops_mul_eq_inf_pow]; rfl

end SteinbergRankThree.Hodge.Spot
