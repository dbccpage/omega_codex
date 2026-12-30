import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.SylvesterRanks
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal
variable {𝔻 R Λ : Type} [AddCommGroup 𝔻] [Ring R] [Ring Λ] {𝓡 : Graded 𝔻 R} {ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞} {N : SubquotientModule₂ 𝔻 R Λ} {x : Module.End Λ N.V}

variable (N 𝓡) in
def SubquotientModule₂.ends : Subring (Module.End Λ N.V) where
  carrier := {x | (∀ ⦃a b s⦄, s ∈ 𝓡.sec (b - a) → Commute x (N.act a b s)) ∧ ∀ t ξ, (ξ ∈ N.top t → x ξ ∈ N.top t) ∧ (ξ ∈ N.bot t → x ξ ∈ N.bot t)}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := ⟨fun _ _ _ m => (h.1 m).add_left (k.1 m), fun t ξ => ⟨fun m => add_mem ((h.2 t ξ).1 m) ((k.2 t ξ).1 m), fun m => add_mem ((h.2 t ξ).2 m) ((k.2 t ξ).2 m)⟩⟩
  mul_mem' h k := ⟨fun _ _ _ m => (h.1 m).mul_left (k.1 m), fun t ξ => ⟨(h.2 t _).1 ∘ (k.2 t ξ).1, (h.2 t _).2 ∘ (k.2 t ξ).2⟩⟩

theorem SubquotientModule₂.Stable.map {A} (h : N.Stable 𝓡 A) (m : x ∈ N.ends 𝓡) : N.Stable 𝓡 fun t => (A t).map x := by
  rintro a b s k _ ⟨ξ, i, rfl⟩; exact ⟨_, h k _ i, congr($((m.1 k).eq) ξ)⟩

theorem IsRank.map_le (r : IsRank 𝓡 ρ) (h : N.Over 𝓡) {A} (a : N.Stable 𝓡 A) (m : x ∈ N.ends 𝓡) : ρ (N.sub fun t => (A t).map x) ≤ ρ (N.sub A) :=
  r.onto (N := N.sub A) (N' := N.sub _) (f := fun _ => x) ⟨h.sub a, h.sub (a.map m), fun i => mem_sup_left ⟨_, i, rfl⟩, fun _ => (m.2 ..).2,
    fun {_ _ _ ξ} k _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 congr($((m.1 k).eq) ξ)) (zero_mem (N.bot _))⟩ fun _ => (h.sub (a.map m)).part_le.trans le_sup_left

theorem IsRank.corner {K : Type} [OpField K] (r : IsRank 𝓡 ρ) (h : N.Over 𝓡) (fin : ρ N ≠ ∞) (κ : K →+* Module.End Λ N.V) (mem : ∀ c, κ c ∈ N.ends 𝓡) (c : K) :
    ρ (N.sub fun t => (N.top t).map (κ c)) = .ofReal ‖c‖ * ρ N := by
  let im (x : N.ends 𝓡) t := (N.top t).map x.1
  have st (x) : N.Stable 𝓡 (im x) := h.top.map x.2
  have mul (x y) : im (x * y) = fun t => (im y t).map x.1 := funext fun _ => map_comp ..
  have right (x y) : ρ (N.sub (im (x * y))) ≤ ρ (N.sub (im y)) := mul x y ▸ r.map_le h (st y) x.2
  have sub (x y) : im (x * y) ≤ im x := mul x y ▸ fun t => map_mono (map_le_iff_le_comap.2 fun ξ => (y.2.2 t ξ).1)
  let φ := κ.codRestrict _ mem
  let n (x : K) := ρ (N.sub (im (φ x)))
  have one : n 1 = ρ N := by simp [n, im, Module.End.one_eq_id]
  replace right (x y) : n (x * y) ≤ n y := by simpa only [n, map_mul] using right (φ x) (φ y)
  replace sub {x y} (d : x ∣ y) : im (φ y) ≤ im (φ x) := by obtain ⟨z, rfl⟩ := d; exact map_mul φ x z ▸ sub _ _
  have left (x y) : n (x * y) ≤ n x := by
    obtain ⟨z, e⟩ := OpField.regular (x * y)
    exact (congrArg (fun A => ρ (N.sub A)) ((sub ⟨y, by rw [mul_assoc _ x y, e]⟩).antisymm (sub ⟨_, mul_assoc (x * y) z x⟩))).trans_le (right ..)
  have f (x) : n x ≠ ∞ := ne_top_of_le_ne_top fin (by simpa only [mul_one, one] using right x 1)
  have split {e x y : K} (a : e * x = x) (b : x * e = x) (c : e * y = 0) (d : y * e = 0) : n (x + y) = n x + n y := by
    have : im (φ (x + y)) = im (φ x) ⊔ im (φ y) := le_antisymm (map_add φ x y ▸ fun _ => map_add_le ..)
      (_root_.sup_le (sub ⟨e, by simp [add_mul, b, d]⟩) (sub ⟨1 - e, by simp [mul_sub, add_mul, b, d]⟩))
    refine (congrArg (fun A => ρ (N.sub A)) this).trans ((r.sup_le h (st _) (st _)).antisymm (r.le_sup h (st _) (st _) ?_))
    rintro t _ ⟨⟨ξ, -, rfl⟩, m⟩
    obtain ⟨_, ⟨η, -, rfl⟩, β, m, k : κ y η + β = κ x ξ⟩ := mem_sup.1 m
    have := ((mem e).2 t β).2 m
    rwa [eq_sub_of_add_eq' k, map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, a, c, map_zero, LinearMap.zero_apply, sub_zero] at this
  have add (x y) : n (x + y) ≤ n x + n y := by
    obtain ⟨z, e⟩ := OpField.regular (x + y)
    refine le_trans (congrArg (fun A => ρ (N.sub A)) (le_antisymm ?_ ?_)).le
      ((r.sup_le h (st (φ ((x + y) * z * x))) (st (φ ((x + y) * z * y)))).trans (add_le_add (right ..) (right ..)))
    · nth_rw 1 [← e, mul_add, map_add]; exact fun _ => map_add_le ..
    · exact _root_.sup_le (sub ⟨_, mul_assoc ..⟩) (sub ⟨_, mul_assoc ..⟩)
  change n c = _
  obtain z | z := eq_or_ne (ρ N) 0
  · simpa [one, z] using right c 1
  have p := ENNReal.toReal_pos z fin
  let ν : Norm K := ⟨fun x => (n x).toReal / (ρ N).toReal⟩
  have le {x y} (l : n x ≤ n y) := div_le_div_of_nonneg_right (ENNReal.toReal_mono (f _) l) p.le
  have rank : @Hall.IsRank K _ ν := @Hall.IsRank.mk K _ ν ((div_eq_one_iff_eq p.ne').2 (congrArg _ one))
    (fun x y => (div_le_div_of_nonneg_right (ENNReal.toReal_le_add (add x y) (f _) (f _)) p.le).trans (add_div ..).le) (fun _ _ => le (left ..)) (fun _ _ => le (right ..))
    fun a b c d => (congrArg (· / _) ((congrArg _ (split a b c d)).trans (ENNReal.toReal_add (f _) (f _)))).trans (add_div ..)
  have e := Hall.norm_act (A := K) (.id K) c
  rw [← e, ← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul' p.le]
  exact (ENNReal.ofReal_toReal (f c)).symm.trans (congrArg _ (div_mul_cancel₀ _ p.ne').symm)

end FormsAsCovers.Blur.ModuleRanks
