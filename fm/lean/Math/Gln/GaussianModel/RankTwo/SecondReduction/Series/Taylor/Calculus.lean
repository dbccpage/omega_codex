import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.JetRankBound
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.ContinuousFamilies

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι κ : Type} [Finite ι] [Finite κ]

namespace Taylor
omit [Sheaves L] [Places L]

theorem excess_sup_eq_add₃ (X Y Z : L.Sub ι) : exc (X ⊔ Y) Z = exc X (Y ⊔ Z) + exc Y Z := by simp [exc, sup_assoc]

theorem excess_eq_add_excess_inf_of_le (X : L.Sub ι) {Y Z} (l : Z ≤ Y) : exc X Z = exc X Y + exc (X ⊓ Y) Z := by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, l]

theorem excess_map_eq_excess_comap₃ (f : Mat ι κ) (X : L.Sub ι) (Y) : exc (X.map f) Y = exc X (Y.comap f) := by
  refine le_antisymm ((excess_mono₃ le_rfl ((gc f).l_u_le Y)).trans (excess_map_le₃ ..)) ((excess_mono₃ ((gc f).le_u_l X) le_rfl).trans (excess_comap_le₄ ..))

end Taylor

namespace HugePrime

def Into (Φ : HugePrime Q W) (F : Q.Factor) (ψ : Posn → ℝ) (ε : ℝ) (R : Posn → Φ.K.Mod ι) (Z : L.Sub ι) : Prop :=
  ∀ᶠ α in shortThinStrips, ∀ u, Φ.outside F ψ α Z (R u) u ≤ ε

variable {Φ : HugePrime Q W} {F : Q.Factor} {ψ ψ' : Posn → ℝ} {δ ε ε' η : ℝ} {R R' : Posn → Φ.K.Mod ι} {T : Posn → Φ.K.Mod κ} {Z Z' : L.Sub ι} {V : L.Sub κ}

theorem IsTaylor.toInto (z : Φ.IsTaylor F ψ ε R Z) : Φ.Into F ψ ε R Z := z.into

theorem into_K (p : Profile ψ) (c : Continuous ψ) (e : 0 < ε) : Φ.Into F ψ ε (fun _ => ⊥) ((F.K ψ).pow ι) := Φ.outside_K F p c e

theorem into_baseSubspace (Z : L.Sub ι) : Φ.Into F ψ 0 (fun _ => lat (Φ.old Z)) Z := .of_forall fun α u => by
  rw [outside, len_of_le, mul_zero, zero_div]; exact le_sup_of_le_left le_sup_left

namespace Into
variable (z : Φ.Into F ψ ε R Z)
include z

theorem nonneg : 0 ≤ ε := have ⟨_, h, a⟩ := (z.and (eventually_isProfileOfMassLeWidth F)).exists; (Φ.outside_nonneg a).trans (h 0)

theorem mono (e : ε ≤ ε') : Φ.Into F ψ ε' R Z := Eventually.mono z fun _ h u => (h u).trans e

theorem imp (l : Z' ≤ Z) (r : ∀ u, R u ⊔ ball (Φ.depth ψ u) ≤ R' u ⊔ ball (Φ.depth ψ' u)) : Φ.Into F ψ' ε R' Z' := by
  filter_upwards [z, eventually_isProfileOfMassLeWidth F] with α h a u using (Φ.outside_mono a l (r u)).trans (h u)

theorem anti (l : Z' ≤ Z) : Φ.Into F ψ ε R Z' := z.imp l fun _ => le_rfl

theorem smaller (l : ψ' ≤ ψ) : Φ.Into F ψ' ε R Z := z.imp le_rfl fun u => by grw [Φ.depth_mono (l u)]

theorem sup (z' : Φ.Into F ψ ε' R' Z') : Φ.Into F ψ (ε + ε') (fun u => R u ⊔ R' u) (Z ⊔ Z') := by
  filter_upwards [z, z', eventually_isProfileOfMassLeWidth F] with α h h' a u
  exact (Φ.outside_sup_le a).trans (add_le_add ((Φ.outside_mono a le_rfl (by gcongr; simp)).trans (h u)) ((Φ.outside_mono a le_rfl (by gcongr; simp)).trans (h' u)))

theorem sup_K (p : Profile ψ) (c : Continuous ψ) (e : ε < η) : Φ.Into F ψ η R (Z ⊔ (F.K ψ).pow ι) := by simpa using z.sup (into_K p c (sub_pos.2 e))

theorem map (f : Mat ι κ) : Φ.Into F ψ ε (fun u => (R u).map f) (Z.map f) := by
  filter_upwards [z, eventually_isProfileOfMassLeWidth F] with α h a u using (Φ.outside_map_le a f).trans (h u)

theorem prod (v : Φ.Into F ψ ε' T V) : Φ.Into F ψ (ε + ε') (fun u => (R u).prod (T u)) (Z.prod V) := by
  simpa only [prod_eq_sup] using (z.map .inl).sup (v.map .inr)

theorem copy (g) : Φ.Into (F.copy g) ψ ε (fun u => move g (R u)) (perm g Z) := by simpa only [Into, outside_copy] using z

theorem near (r : Φ.Family F.sitesᶜ R) (r' : ∀ u, Lies F.sitesᶜ (R' u)) (d : 0 ≤ δ)
    (h : ∀ u, ψ u ≠ 0 → len (R u) (R' u ⊔ ball (Φ.depth ψ u)) ≤ δ * (Φ.unit * exp u.1)) : Φ.Into F ψ (ε + δ) R' Z := by
  filter_upwards [z, eventually_isProfileOfMassLeWidth F] with α k a u
  by_cases n : ψ u = 0
  · rw [Φ.outside_of_zero n.le]; exact add_nonneg z.nonneg d
  · exact (Φ.outside_le_add a (r.lies u) (r' u) (r.le u)).trans (add_le_add (k u) ((div_le_iff₀ (Φ.scale_pos u)).2 (h u n)))

theorem inf_comap (v : Φ.Into F ψ ε' T V) (r : ∀ u, Lies F.sitesᶜ (R u)) (t : ∀ u, Lies F.sitesᶜ (T u)) (f : Mat ι κ) :
    Φ.Into F ψ (ε + ε') (fun u => R u ⊓ (T u ⊔ ball (Φ.depth ψ u)).comap f) (Z ⊓ V.comap f) := by
  filter_upwards [z.anti (inf_le_left (b := V.comap f)), v.anti (Lin.Sub.map_le_iff.2 (inf_le_right (a := Z) (b := V.comap f))), eventually_isProfileOfMassLeWidth F] with α h h' a u
  have k := Φ.outside_inf_le (ψ := ψ) (Z := Z ⊓ V.comap f) (u := u) (R' := (T u ⊔ ball (Φ.depth ψ u)).comap f) a (r u) (by sites [t u])
  rw [Φ.outside_comap a (t u), sup_eq_left.2 ((ball_le_comap f _).trans (comap_mono f le_sup_right))] at k
  exact k.trans (add_le_add (h u) (h' u))

theorem width_mul_excess_le_total_add (r : Φ.Family F.sitesᶜ R) (p : Profile ψ) : F.width * exc Z ((F.K ψ).pow ι) ≤ Φ.total ψ R + extent ψ * ε := by
  refine le_of_forall_pos_le_add fun δ d => ?_
  obtain ⟨α, h, a, k⟩ := (z.and ((eventually_isProfileOfMassLeWidth F).and (Φ.width_mul_excess_pow_le_integral (ι := ι) F p d))).exists
  obtain ⟨g, i, e, m⟩ := Taylor.exists_majorant p z.nonneg
  rw [add_comm (Φ.total ψ R), ← e, total, ← integral_add i (r.integrable p)]
  refine k Z _ (i.add (r.integrable p)) fun u => ?_
  grw [Φ.outside_le_add a (r.lies u) (Class.bot _) (r.le u), bot_sup_eq, m u _ (fun n => (Φ.outside_of_zero n.le).le) fun _ => h u]

theorem excess_le_totalMod (z' : Φ.IsTaylor F ψ ε' R' Z') (r : Φ.Family F.sitesᶜ R) (r' : Φ.Family F.sitesᶜ R') (p : Profile ψ) :
    F.width * exc Z (Z' ⊔ (F.K ψ).pow ι) ≤ Φ.totalMod ψ R R' + extent ψ * (ε + ε') + ε' := by
  have h := (z.sup z'.toInto).width_mul_excess_le_total_add (r.sup r') p
  rw [r.total_sup r' p, Taylor.excess_sup_eq_add₃] at h; linarith [z'.full]

theorem excess_le_of_isTaylor (z' : Φ.IsTaylor F ψ ε' R Z') (r : Φ.Family F.sitesᶜ R) (p : Profile ψ) :
    F.width * exc Z (Z' ⊔ (F.K ψ).pow ι) ≤ extent ψ * (ε + ε') + ε' := by
  have h (u) : len (R u) (R u ⊔ ball (Φ.depth ψ u)) = 0 := len_of_le le_sup_left
  simpa [totalMod, h] using z.excess_le_totalMod z' r r p

end Into

theorem isTaylor_baseSubspace (o : On F.sitesᶜ Z) (p : Profile ψ) (m : mass ψ ≤ F.width) : Φ.IsTaylor F ψ 0 (fun _ => lat (Φ.old Z)) Z := by
  refine ⟨into_baseSubspace Z, ?_⟩
  rw [total_lat (fun _ => Φ.rk_baseSubspace Z) p.nonneg, exc, rk_pow]; linear_combination F.corank_sup_kernel_pow p m o + Nat.card ι * F.rk_K p m

theorem isTaylor_top (p : Profile ψ) (m : mass ψ ≤ F.width) : Φ.IsTaylor F ψ 0 (fun _ => ball 0) (⊤ : L.Sub ι) := by
  simpa using isTaylor_baseSubspace (Φ := Φ) (Z := (⊤ : L.Sub ι)) (Class.top _) p m

theorem isTaylor_bot : Φ.IsTaylor F ψ 0 (fun _ => ⊥) (⊥ : L.Sub ι) := ⟨by simp [outside], by simp [total, exc]⟩

theorem isTaylor_copy (g) : Φ.IsTaylor (F.copy g) ψ ε (fun u => move g (R u)) (perm g Z) ↔ Φ.IsTaylor F ψ ε R Z := by
  have l (u) := len_move g (R u) (ball (Φ.depth ψ u)); simp only [move_ball] at l
  have e : exc (perm g Z) (((F.copy g).K ψ).pow ι) = exc Z ((F.K ψ).pow ι) := by rw [← (perm g).excess_hom_eq Z]; simp
  constructor <;> exact fun z => ⟨by simpa only [outside_copy] using z.into, by simpa only [total, l, e, F.copy_width] using z.full⟩

namespace IsTaylor
variable (z : Φ.IsTaylor F ψ ε R Z)
include z

theorem nonneg : 0 ≤ ε := z.toInto.nonneg

theorem mono (e : ε ≤ ε') : Φ.IsTaylor F ψ ε' R Z := ⟨z.toInto.mono e, by grw [z.full, e]⟩

theorem congr (h : ∀ u, R u ⊔ ball (Φ.depth ψ u) = R' u ⊔ ball (Φ.depth ψ u)) : Φ.IsTaylor F ψ ε R' Z :=
  ⟨z.toInto.imp le_rfl fun u => (h u).le, by simpa only [total, fun u => len_congr_left (h u)] using z.full⟩

theorem of_le (l : Z' ≤ Z) (h : F.width * exc Z (Z' ⊔ (F.K ψ).pow ι) ≤ δ) : Φ.IsTaylor F ψ (ε + δ) R Z' := by
  have e := Taylor.excess_sup_eq_add₃ Z Z' ((F.K ψ).pow ι); rw [sup_eq_left.2 l] at e
  exact ⟨(z.toInto.anti l).mono (le_add_of_nonneg_right ((mul_nonneg F.width_pos.le (exc_nonneg ..)).trans h)), by linear_combination z.full + F.width * e + h⟩

theorem copy (g) : Φ.IsTaylor (F.copy g) ψ ε (fun u => move g (R u)) (perm g Z) := (isTaylor_copy g).2 z

theorem sup_K (p : Profile ψ) (c : Continuous ψ) (e : ε < η) : Φ.IsTaylor F ψ η R (Z ⊔ (F.K ψ).pow ι) :=
  ⟨z.toInto.sup_K p c e, by simpa [exc] using (z.mono e.le).full⟩

theorem width_mul_excess_sup_pow_le_integral (r : Φ.Family F.sitesᶜ R) (p : Profile ψ) (e : (extent ψ + 1) * ε < η) : ∀ᶠ α in shortThinStrips, ∀ (U : L.Sub ι) (g : Posn → ℝ), Integrable g →
    (∀ u, Φ.outside F ψ α U (R u) u ≤ g u) → F.width * exc U (Z ⊔ (F.K ψ).pow ι) ≤ (∫ u, g u) + η := by
  filter_upwards [z.into, eventually_isProfileOfMassLeWidth F, Φ.width_mul_excess_pow_le_integral (ι := ι) F p (sub_pos.2 e)] with α h a k U g i b
  obtain ⟨f, j, e, m⟩ := Taylor.exists_majorant p z.nonneg
  have l := k (U ⊔ Z) _ ((i.add j).add (r.integrable p)) fun u => by
    grw [Φ.outside_le_add a (r.lies u) (Class.bot _) (r.le u), bot_sup_eq, Φ.outside_sup_le a, b, m u _ (fun n => (Φ.outside_of_zero n.le).le) fun _ => h u]; rfl
  rw [integral_add' (i.add j) (r.integrable p), integral_add' i j, Taylor.excess_sup_eq_add₃, ← total] at l; linarith [z.full]

theorem totalMod_map_le (v : Φ.Into F ψ ε' T V) (r : Φ.Family F.sitesᶜ R) (t : Φ.Family F.sitesᶜ T) (p : Profile ψ) (c : Continuous ψ) (f : Mat ι κ) :
    Φ.totalMod ψ (fun u => (R u).map f) T ≤ F.width * exc (Z.map f) (V ⊔ (F.K ψ).pow κ) + extent ψ * (ε + ε') + ε := by
  refine Taylor.le_of_small (extent ψ) fun δ d => ?_
  have h := (z.toInto.inf_comap (v.sup_K p c (lt_add_of_pos_right _ d)) r.lies t.lies f).width_mul_excess_le_total_add (r.inf_comap t (Φ.continuous_depth c) f) p
  have k := z.full
  rw [r.total_exact t p c f, Taylor.excess_eq_add_excess_inf_of_le Z (Y := (V ⊔ (F.K ψ).pow κ).comap f) ((pow_le_comap _ f).trans (comap_mono f le_sup_right))] at k
  rw [Taylor.excess_map_eq_excess_comap₃]; linarith

theorem totalMod_le (z' : Φ.Into F ψ ε' R' Z') (r : Φ.Family F.sitesᶜ R) (r' : Φ.Family F.sitesᶜ R') (p : Profile ψ) (c : Continuous ψ) :
    Φ.totalMod ψ R R' ≤ F.width * exc Z (Z' ⊔ (F.K ψ).pow ι) + extent ψ * (ε + ε') + ε := by simpa using z.totalMod_map_le z' r r' p c 1

theorem prod (v : Φ.IsTaylor F ψ ε' T V) (r : Φ.Family F.sitesᶜ R) (t : Φ.Family F.sitesᶜ T) (p : Profile ψ) :
    Φ.IsTaylor F ψ (ε + ε') (fun u => (R u).prod (T u)) (Z.prod V) := by
  refine ⟨z.toInto.prod v.toInto, ?_⟩
  rw [r.total_prod t p, pow_sum, excess_prod₂]; linarith [z.full, v.full]

theorem map (r : Φ.Family F.sitesᶜ R) (p : Profile ψ) (c : Continuous ψ) (f : Mat ι κ) :
    Φ.IsTaylor F ψ ((extent ψ + 1) * ε) (fun u => (R u).map f) (Z.map f) := by
  refine ⟨(z.toInto.map f).mono (by nlinarith [z.nonneg, extent_nonneg ψ]), ?_⟩
  have h := z.totalMod_map_le isTaylor_bot.toInto r .bot p c f
  simp only [totalMod, bot_sup_eq] at h; rw [total]; linarith

theorem sup (z' : Φ.IsTaylor F ψ ε' R' Z') (r : Φ.Family F.sitesᶜ R) (r' : Φ.Family F.sitesᶜ R') (p : Profile ψ) (c : Continuous ψ) :
    Φ.IsTaylor F ψ ((extent ψ + 1) * (ε + ε')) (fun u => R u ⊔ R' u) (Z ⊔ Z') := by
  refine ⟨(z.toInto.sup z'.toInto).mono (by nlinarith [z.nonneg, z'.nonneg, extent_nonneg ψ]), ?_⟩
  rw [r.total_sup r' p, Taylor.excess_sup_eq_add₃]; linarith [z.totalMod_le z'.toInto r r' p c, z'.full]

theorem inf_comap (v : Φ.IsTaylor F ψ ε' T V) (r : Φ.Family F.sitesᶜ R) (t : Φ.Family F.sitesᶜ T) (p : Profile ψ) (c : Continuous ψ) (f : Mat ι κ)
    (e : (extent ψ + 1) * (ε + ε') < η) : Φ.IsTaylor F ψ η (fun u => R u ⊓ (T u ⊔ ball (Φ.depth ψ u)).comap f) (Z ⊓ (V ⊔ (F.K ψ).pow κ).comap f) := by
  refine ⟨(z.toInto.inf_comap (v.toInto.sup_K (η := η - ε) p c (by nlinarith [z.nonneg, v.nonneg, extent_nonneg ψ])) r.lies t.lies f).mono (by simp), ?_⟩
  have h := (z.toInto.map f).excess_le_totalMod v (r.map f) t p
  have k := z.full
  rw [r.total_exact t p c f, Taylor.excess_eq_add_excess_inf_of_le Z (Y := (V ⊔ (F.K ψ).pow κ).comap f) ((pow_le_comap _ f).trans (comap_mono f le_sup_right))] at k
  rw [Taylor.excess_map_eq_excess_comap₃] at h; linarith

theorem inf (z' : Φ.IsTaylor F ψ ε' R' Z') (r : Φ.Family F.sitesᶜ R) (r' : Φ.Family F.sitesᶜ R') (p : Profile ψ) (c : Continuous ψ)
    (e : (extent ψ + 1) * (ε + ε') < η) : Φ.IsTaylor F ψ η (fun u => R u ⊓ (R' u ⊔ ball (Φ.depth ψ u))) (Z ⊓ (Z' ⊔ (F.K ψ).pow ι)) := by
  simpa using z.inf_comap z' r r' p c 1 e

theorem comap (r : Φ.Family F.sitesᶜ R) (p : Profile ψ) (c : Continuous ψ) (m : mass ψ ≤ F.width) (f : Mat κ ι) (e : (extent ψ + 1) * ε < η) :
    Φ.IsTaylor F ψ η (fun u => ball 0 ⊓ (R u ⊔ ball (Φ.depth ψ u)).comap f) ((Z ⊔ (F.K ψ).pow ι).comap f) := by
  simpa using (isTaylor_top p m).inf_comap z (.const (by simp) le_rfl) r p c f (by simpa using e)

theorem near (r : Φ.Family F.sitesᶜ R) (r' : Φ.Family F.sitesᶜ R') (p : Profile ψ) (d : 0 ≤ δ)
    (h : ∀ u, ψ u ≠ 0 → len (R u) (R' u ⊔ ball (Φ.depth ψ u)) ≤ δ * (Φ.unit * exp u.1))
    (h' : ∀ u, ψ u ≠ 0 → len (R' u) (R u ⊔ ball (Φ.depth ψ u)) ≤ δ * (Φ.unit * exp u.1)) : Φ.IsTaylor F ψ (ε + (extent ψ + 1) * δ) R' Z := by
  refine ⟨(z.toInto.near r r'.lies d h).mono (by nlinarith [extent_nonneg ψ]), ?_⟩
  grw [r'.total_mono (r'.sup r) p p le_rfl fun _ => le_sup_left, r'.total_sup r p, r'.totalMod_le r p d h', z.full]; linarith

theorem smaller (r : Φ.Family F.sitesᶜ R) (p : Profile ψ) (c : Continuous ψ) (q : Profile ψ') (l : ψ' ≤ ψ) : Φ.IsTaylor F ψ' ((extent ψ + 1) * ε) R Z := by
  refine ⟨(z.toInto.smaller l).mono (by nlinarith [z.nonneg, extent_nonneg ψ]), Taylor.le_of_small (extent ψ + 2 * Nat.card ι) fun δ d => ?_⟩
  obtain ⟨φ, s, k, le, near⟩ : ∃ φ : Posn → ℝ, Profile φ ∧ Continuous φ ∧ φ ≤ ψ ∧ ∫ u, |ψ' u - φ u| ≤ δ := by
    obtain ⟨φ, s, k, -, near⟩ := q.exists_continuous isOpen_univ (Set.subset_univ _) d
    exact ⟨φ ⊓ ψ, s.inf p, k.inf c, inf_le_right, (integral_mono (q.integrable.sub (s.inf p).integrable).abs (q.integrable.sub s.integrable).abs
      fun u => by have := l u; simp only [Pi.sub_apply, Pi.inf_apply]; grind).trans near.le⟩
  have b (u) : (ball (Φ.depth φ u) ⊔ ball (Φ.depth ψ u) : Φ.K.Mod ι) = ball (Φ.depth φ u) := sup_eq_left.2 (ball_le_ball (Φ.depth_mono (le u)))
  have h := z.totalMod_le ((into_K s k d).imp le_rfl fun u => by rw [b, bot_sup_eq]) r (.ball (Φ.continuous_depth k) fun u => Φ.depth_nonneg (s.nonneg u)) p c
  simp only [totalMod, b] at h
  have w := F.width_pos
  have m : F.width * exc ((F.K ψ').pow ι) ((F.K φ).pow ι) ≤ Nat.card ι * δ := by grw [excess_pow, mul_left_comm, excess_le_dist₂, F.dist_K_le q s, near]
  grw [← total, ← le_sup_left (b := (F.K ψ).pow ι), excess_triangle₄ Z ((F.K ψ').pow ι)] at h
  grw [r.total_le_add s q, near]; linarith

theorem abs_le (r : Φ.Family F.sitesᶜ R) (p : Profile ψ) (c : Continuous ψ) (q : Profile ψ') (l : ψ' ≤ ψ) :
    |F.width * exc Z ((F.K ψ').pow ι) - Φ.total ψ' R| ≤ (extent ψ + 1) * ε := by
  have h := (z.toInto.smaller l).width_mul_excess_le_total_add r q; have := z.nonneg
  grw [extent_mono q p l] at h; exact _root_.abs_le.2 ⟨by linarith [(z.smaller r p c q l).full], by linarith⟩

end IsTaylor

theorem isTaylor_K {φ : Posn → ℝ} (q : Profile φ) (c : Continuous φ) (p : Profile ψ) (m : mass (φ ⊔ ψ) ≤ F.width) (e : 0 < ε) :
    Φ.IsTaylor F ψ ε (fun u => ball (Φ.depth φ u)) ((F.K φ).pow ι) := by
  refine ⟨(into_K q c e).imp le_rfl fun u => by rw [bot_sup_eq]; exact le_sup_left, ?_⟩
  have t : Φ.total ψ (fun u => (ball (Φ.depth φ u) : Φ.K.Mod ι)) = Nat.card ι * mass (φ ⊔ ψ - φ) := by
    rw [total, mass, ← integral_const_mul]; congr with u
    rw [← len_inf, ball_inf_ball, len_ball_ball (le_max_left ..), depth, depth, ← mul_max_of_nonneg _ _ (Φ.scale_pos u).le]
    simp only [Pi.sub_apply, Pi.sup_apply]; field [Φ.unit_pos.ne']
  rw [t, mass_sub (q.sup p) q, excess_pow, excess_eq_rank_sub_rank_inf₂, ← F.K_sup q p]
  linear_combination Nat.card ι * (F.rk_K (q.sup p) m - F.rk_K q ((mass_mono q (q.sup p) le_sup_left).trans m)) + e.le

end HugePrime
end RankTwoForms.Integers
