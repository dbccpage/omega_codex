import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Tests.Filtration

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {H : (convex P).Convex}

def oddCopy : Y.Ring →+* Y.Ring := od.compLeft ℕ

variable {Y} {s t : Y.Ring} {a b c g : Deg H} {D : P → ℝ} {M : Y.Mod H}

theorem exists_oddCopy_eq (s : Y.Ring) : ∃ γ : 𝔖, Y.oddCopy s = γ • s := (exists_move_eq TestsBoundedBy.odd s).imp fun _ e =>
  funext fun n => (map_move TestsBoundedBy.odd (fun s : Y.Ring => s n) (fun _ _ => rfl) s).symm.trans (congrFun e n)

theorem oddCopy_mem (m : s ∈ Y.all.sec D) : Y.oddCopy s ∈ Y.all.sec D := let ⟨γ, e⟩ := exists_oddCopy_eq s; e ▸ Y.hasSwaps.copy γ m

theorem reach_copy (f : elen (M.obj a) ≠ ⊤) (m : s ∈ Y.all.sec ↑(b - a)) (γ : 𝔖) : reach M a b (γ • s) = reach M a b s := by
  have le {s} (m : s ∈ Y.all.sec ↑(b - a)) (γ : 𝔖) : reach M a b (γ • s) ≤ reach M a b s := by
    obtain ⟨θ, x, θ', y, -, e⟩ := Y.hasSwaps γ s
    replace x : θ ∈ Y.all.sec ↑(b - b) := by simpa using x
    exact e ▸ (reach_mul_le' f (by simpa using y) (Y.all.mul_mem_sub m x)).trans (reach_mul_le f m x)
  exact (le m γ).antisymm (by simpa using le (Y.hasSwaps.copy γ m) γ⁻¹)

def sectionMap (M : Y.Mod H) (a b : Deg H) (m : s ∈ Y.all.sec ↑(b - a)) : (spread M).twist a ⟶ (spread M).twist b :=
  have k (g : Deg H) : Y.oddCopy s ∈ Y.all.sec ↑(g + b - (g + a)) := oddCopy_mem (by rwa [add_sub_add_left_eq_sub])
  GrMod.homMk (fun g => (ModuleCat.restrictScalars _).map (mul M (g + a) (g + b) (Y.oddCopy s))) fun g h x n => by
    obtain ⟨t, o, rfl⟩ := exists_of n
    have l (c : Deg H) : t ∈ Y.all.sec ↑(h + c - (g + c)) := by rwa [add_sub_add_right_eq_sub]
    have e c v : unspread M (h + c) (((spread M).twist c).act g h (Y.all.of (h - g) t) v) = mul M (g + c) (h + c) (Y.toEven t) (unspread M _ v) := by
      rw [← unspread_mul M (l c), mul, add_sub_add_right_eq_sub]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => (congrArg (mul M (h + a) (h + b) (Y.oddCopy s)) (e a v)).trans (.trans ?_ (e b _).symm))
    refine (mul_mul (toEven_mem (l a)) (k h) _).trans (.trans ?_ (mul_mul (k g) (toEven_mem (l b)) (unspread M _ v)).symm)
    rw [show Y.toEven t * Y.oddCopy s = Y.oddCopy s * Y.toEven t from funext fun n => (evenEmbedding_apart_oddEmbedding (t n) (s n)).commute]

variable (m : s ∈ Y.all.sec ↑(b - a))

theorem unspread_sectionMap (v) : unspread M (g + b) ((sectionMap M a b m).app g v) = mul M (g + a) (g + b) (Y.oddCopy s) (unspread M _ v) := rfl

theorem sectionMap_comp (n : t ∈ Y.all.sec ↑(c - b)) : sectionMap M a b m ≫ sectionMap M b c n = sectionMap M a c (Y.all.mul_mem_sub m n) := by
  ext g v
  exact (mul_mul (M := M) (a := g + a) (b := g + b) (c := g + c) (oddCopy_mem (by simpa using m)) (oddCopy_mem (by simpa using n)) (unspread M _ v)).trans
    (by rw [← map_mul]; rfl)

theorem sectionMap_add (n : t ∈ Y.all.sec ↑(b - a)) : sectionMap M a b (add_mem m n) = sectionMap M a b m + sectionMap M a b n := by
  ext g v
  change mul M (g + a) (g + b) (Y.oddCopy (s + t)) (unspread M _ v) = _
  rw [map_add, mul, of_add (oddCopy_mem (by simpa using m)) (oddCopy_mem (by simpa using n)), map_add]; rfl

theorem rank_sectionMap (f : elen (M.obj (g + a)) ≠ ⊤) : (Rk ((sectionMap M a b m).app g).hom.range ⊥).toReal = reach M (g + a) (g + b) s := by
  obtain ⟨γ, e⟩ := exists_oddCopy_eq s
  rw [← reach_copy f (by simpa using m) γ, ← e]
  exact congrArg _ (Rk_spread (M := M) (a := g + b) (fun _ => .rfl) fun _ => .rfl).symm

end FormsAsCovers.Summit.Model.Over
