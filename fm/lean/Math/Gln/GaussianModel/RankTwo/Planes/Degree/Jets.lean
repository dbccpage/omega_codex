import Gln.GaussianModel.RankTwo.Planes.Degree.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Primes

noncomputable section
namespace RankTwoForms.Planes.Degree
open GaussianFoundations Maass Finset Filter Polynomial
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Theta (ratPrimes)
variable {τ : Scale} {Q : Width τ} [Q.Linear] {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

section
variable {R} (𝒜 : Acts Q R L)

variable (ι κ) in
def jet (t : ℤ) : L.Map ι κ := 𝒜.oper ι κ fun _ p => taylor (t : Qbar) p

theorem jet_mem [PolyClosed R] {Y : L.Sub Unit} (s : 𝒜.Stable Y) {t x} : jet ι κ 𝒜 t x ∈ Y.pow κ ↔ 𝒜.jet ι t (Nat.card κ) x ∈ Y.pow ι := by
  constructor <;> intro h
  · simpa only [jet, 𝒜.oper_oper_cut .id (.taylor (.int t)), Acts.jet, Q.len_nat] using 𝒜.oper_mem (κ' := ι) .id s h
  · convert 𝒜.oper_mem (κ' := κ) .id s h using 1
    rw [𝒜.oper_jet .id (.int t), jet, 𝒜.oper_congr_cut (.taylor (.int t))]
    simp [Q.len_nat, cut_cut_eq]

end
variable [World L] {W : AllFields τ L} {V : L.Div} {θ : ℝ} {d : ℤ}

theorem distinct {p : RayPrime} {t u : ℤ} (o : 0 ≤ θ) (h : ¬(p : ℤ) ∣ t - u) : Distinct (W.Integral (power W p θ)) t u := by
  simpa using Distinct.of_residue (x := t) (y := u) (power_nonneg (W := W) (p := p) o) le_rfl
    (by rwa [map_intCast, map_intCast, ne_comm, Ne, ZMod.intCast_eq_intCast_iff_dvd_sub])

variable (F : Frame W Q)

theorem red_preimage [Fact (W.infty ⊓ V = 0)] (t) (Y : L.Sub Unit) :
    red V ((jet ι κ F.toActs t).preimage (Y.pow κ)) ≤ (jet ι κ (F.mod V) t).preimage ((red V Y).pow κ) := fun x m => by
  rw [Lin.Map.mem_preimage, ← Lax.map_pow]
  exact (F.reduces_oper (.taylor (.int t))).mapsTo (fun _ => Lin.Map.mem_preimage.1) x m

def Jets.ofFrame {S} (s : S ⊆ F.sitesᶜ) (n k : ℕ) : Jets W S Q.scale n k where
  long := jet _ _ F.toActs
  short ζ := jet _ _ F.toActs ζ
  bdl t := F.bdl_hasMap_oper (.taylor (.int t))
  mor ζ := by
    refine F.mor _ _ (entries_operMatrix fun j l => ?_)
    simp only [taylor_X_pow]
    refine (Coeffs.X_add_C_pow _ (Q.ratio_N (Q.ratio_len n.cast_nonneg)) (l.mono fun _ h => by simpa [Q.len_nat] using h.le)).mono
      fun _ h => AllFields.SizeOn.mono h fun z => ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (taylorSize_int (W := W) ζ z) (mul_nonneg n.cast_nonneg Q.scale_nonneg)
  injective {Z x} l h := Acts.mem_bot_pow.1 <| F.mem_of_jets (s := Z) (c := fun ζ : ℕ => (ζ : ℤ)) (ε := fun _ => Nat.card Unit) (by simp) (by simp)
    (by simp [Set.Pairwise]) F.Stable.bot (by rw [F.polys_eq_top (by simpa)]; trivial) fun ζ m => (jet_mem _ F.Stable.bot).1 (Acts.mem_bot_pow.2 (h ζ m))
  taylor {t ζ V Y} m d o := by
    have := Fact.mk (infty_inf m)
    have s := F.stable_mod (V := V) (On.redOn (On.mono o s))
    grw [red_preimage, jet, F.red_oper (.taylor (.int _))]
    refine Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 (Lin.Sub.mem_pow.1 ((jet_mem _ s (t := ζ) (x := x)).2 ?_) ())
    rw [← (F.mod V).jet_jet (.int t) (.int ζ) (by simp) k.cast_nonneg (F.kills m.1 ?_)]
    · exact Acts.jet_mem _ (.sub (.int _) (.int _)) _ s (by simpa [add_comm] using (jet_mem _ s).1 (Lin.Map.mem_preimage.1 h))
    · simpa using d (Q.ratio_N (Q.ratio_len k.cast_nonneg))
  interpolate {p θ Z Y} X θ0 l d o := by
    have m := modulus_power (W := W) (p := p) θ0
    have := Fact.mk (infty_inf m)
    have s := F.stable_mod (V := power W p θ) (On.redOn (On.mono o s))
    let K t A := (jet (Fin n) (Fin (k + 1)) (F.mod (power W p θ)) t).preimage ((red _ A).pow _)
    calc _ ≤ exc (Z.inf fun t => K t (X t)) (Z.inf (K · Y)) := excess_mono₃ (Finset.le_inf fun t i => (Lax.mono _ (inf_le i)).trans (red_preimage ..)) fun x h =>
            (F.mod _).mem_of_jets (s := Z) (c := Int.cast) (ε := fun _ => Nat.card (Fin (k + 1))) (by simp) (fun _ _ => by positivity)
              (d.mono' fun _ _ => distinct θ0.le) s (by rw [Acts.polys_eq_top _ (by simpa using mod_cast l)]; trivial)
              fun t i => (jet_mem _ s).1 (Lin.Map.mem_preimage.1 (Lin.Sub.mem_finsetInf.1 h t i))
      _ ≤ _ := by
        grw [exc_finsetInf_le_sum₂, mul_sum]; gcongr
        grw [Lin.Map.excess_preimage_le₄, excess_le_dist₂]; simp [distAt_eq m.1]

variable (W) in
theorem nonempty_jets {S : Set Site} {a : ℝ} (c : S.Countable) (o : 0 < a) (n k) : Nonempty (Jets W S a n k) :=
  have ⟨Λ, d⟩ := Levels.exists_fresh (W := W) c
  have := Λ.linear a
  ⟨Λ.scale_width o ▸ .ofFrame (Λ.frame a) (Λ.sites_frame a ▸ d.subset_compl_right) n k⟩

end RankTwoForms.Planes.Degree
