import Gln.GaussianModel.RationalPoints.Height.Basic

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Topology GaussianFoundations.Points.Height
variable {k : Type} [Field k] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  (e : Mat Unit ι) {K : L.Sub ι} {X : L.Sub κ}

namespace Height

def onLattice (K : L.Sub ι) (X : L.Sub κ) : L.Sub (ι × κ) := K.left κ ⊔ X.map ((e.left κ).comp (.pull Prod.snd))

omit [World L] in
theorem mem_onLattice {y} : y ∈ onLattice e K X ↔ ∃ x ∈ X, ∀ a, (fun i => y (i, a)) - e.app (fun _ => x a) ∈ K := by
  rw [onLattice, mem_sup]; constructor
  · rintro ⟨z, m, _, ⟨x, h, rfl⟩, rfl⟩; exact ⟨x, h, by simpa [Pi.sub_def] using m⟩
  · rintro ⟨x, h, m⟩; exact ⟨_, by simpa [Pi.sub_def] using m, _, ⟨x, h, rfl⟩, sub_add_cancel ..⟩

variable (k) (b : Bdl K) (inj : ∀ x, e.app x ∈ K → x = 0)

def lattice : Gauge k L where
  toFun {κ} _ X := ht (onLattice e K X) - Nat.card κ * ht K
  bot := by simp [onLattice, ht_left b]
  prod {κ μ _ _ X Y} h h' := by
    have : onLattice e K (X.prod Y) = ((onLattice e K X).prod (onLattice e K Y)).reindex (Equiv.prodSumDistrib ..).symm := by
      ext y; simp only [mem_reindex, mem_prod, mem_onLattice]
      exact ⟨fun ⟨x, m, q⟩ => ⟨⟨_, m.1, fun a => q (.inl a)⟩, _, m.2, fun a => q (.inr a)⟩, fun ⟨⟨x, m, q⟩, x', m', q'⟩ => ⟨Sum.elim x x', ⟨m, m'⟩, Sum.forall.2 ⟨q, q'⟩⟩⟩
    rw [this, ht_reindex, ht_prod, Nat.card_sum]
    · push_cast; ring
    all_goals unfold onLattice; in_class
  exact {κ μ _ _} f X h := by
    have line {y : ι × κ → L.M} {x : κ → L.M} (q : ∀ a, (fun i => y (i, a)) - e.app (fun _ => x a) ∈ K) (a) :
        (fun i => act (kroneckerOneLeft ι f) y (i, a)) - e.app (fun _ => act f x a) ∈ K := by
      convert act_mem f q a using 1; ext i
      have := act_app_comm f e (fun a _ => x a) a i
      simp only [Pi.sub_apply, act_kroneckerOneLeft, ← this]; exact (congrFun (act_sub ..) a).symm
    have l := ht_kfibre (kroneckerOneLeft ι f) (X := onLattice e K X) (by unfold onLattice; in_class) (Bdl.left (κ := μ) b)
    rw [show _ ⊓ _ = onLattice e K (X ⊓ scalarKer f) from ?_, show scalarMap₂ _ _ ⊔ _ = onLattice e K (X.scalarMap₂ f) from ?_, ht_left b] at l
    · linarith
    · refine le_antisymm (sup_le (scalarMap_le_iff_le_scalarComap.2 fun y m => ?_) le_sup_left) fun y m => ?_
      · obtain ⟨x, m, q⟩ := (mem_onLattice e).1 m; exact (mem_onLattice e).2 ⟨_, act_mem_scalarMap f m, line q⟩
      · obtain ⟨_, ⟨x, m, rfl⟩, q⟩ := (mem_onLattice e).1 m
        refine mem_sup.2 ⟨_, act_mem_scalarMap _ ((mem_onLattice e (y := fun p => e.app (fun _ => x p.2) p.1)).2 ⟨x, m, by simp⟩), _, mem_left.2 fun a => ?_, add_sub_cancel ..⟩
        convert sub_mem (q a) (line (y := fun p => e.app (fun _ => x p.2) p.1) (x := x) (by simp) a) using 1; ext; simp
    · ext y; simp only [mem_inf, mem_onLattice, mem_scalarComap, mem_left, mem_bot]
      refine ⟨fun ⟨⟨x, m, q⟩, z⟩ => ⟨x, ⟨m, funext fun a => congrFun (inj (fun _ => act f x a) ?_) ()⟩, q⟩, fun ⟨x, ⟨m, z⟩, q⟩ => ⟨⟨x, m, q⟩, fun a => ?_⟩⟩
      · simpa using sub_mem (z a) (line q a)
      · simpa [z, ← Pi.zero_def] using line q a

end Height

theorem Point.canonical_le_lattice [Ground k] {P : Point k L} (h : Bdl (P line)) (b : Bdl K) (inj : ∀ x, e.app x ∈ K → x = 0) :
    P.canonical ≤ ht (onLattice e K (P pencil)) - ht K - ht (onLattice e K (⊤ : L.Sub Unit)) := by
  refine ge_of_tendsto' (add_zero (_ - _ : ℝ) ▸ ((tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by norm_num)).const_div_atTop
    (ht (onLattice e K (⊤ : L.Sub Unit)) + ht K)).const_add _) fun r => ?_
  obtain ⟨n, q, f⟩ := hasForms_pow (k := k) r
  have h' {ι : Type} [Finite ι] {E : M k → Submodule k (ι → k)} : Bdl ((2 ^ r • P) E) := smul_mem _ h
  have a := ((isImage_nsmul P _).system_le (lattice k e b inj) h f).trans (Gauge.system_le _ h _)
  have l := canonical_le_pencil h'
  have d : ht ((2 ^ r • P) pencil) ≤ ht (onLattice e K ((2 ^ r • P) pencil)) := by
    convert ht_comap_le ((e.left _).comp (.pull Prod.snd)) (X := onLattice e K _) (Bdl.sup (Bdl.left b) (Bdl.map h'))
    refine le_antisymm (map_le_iff.1 le_sup_right) fun y m => ?_
    obtain ⟨x, m, q⟩ := (mem_onLattice e).1 m
    convert m using 1; ext a; exact sub_eq_zero.1 (congrFun (inj ((fun _ => y a) - fun _ => x a) (by simpa using q a)) ())
  rw [system_pencil h', system_pencil h, q] at a; rw [canonical_two_pow h] at l
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  simp [lattice] at a; linarith

end GaussianFoundations.Points
