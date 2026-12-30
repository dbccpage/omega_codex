import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.NewtonInterpolation

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {i t w Θ Θ' : ℝ} (N : K.Mod Unit)

theorem Plane.res_comp (a : E.Maps κ μ) (b : E.Maps ι κ) (x) : E.res a (E.res b x) = E.res (fun j => a j ∘ₗ b j) x :=
  DFunLike.congr_fun ((Reduction.ValuationRanks.Valuations.HasValue.comp (E.red_op a) (E.red_op b)).unique (E.op_comp a b ▸ E.red_op _)) x

namespace Disc
variable (G : Disc E γ ε) {s : Finset γ} {c : γ}

variable (κ) in
abbrev val (c : γ) : K.Map κ κ := E.op fun j => ofOper (valAt (G.π j) (G.ζ c j) (Q.len ε j))

variable (κ) in
def level (s : Finset γ) (Θ : ℝ) : K.Mod κ := s.inf fun c => (G.val κ c).submodulePreimage ((twist Θ N ⊔ sub (G.A c)).pow κ)

instance [Full N] : Full (G.level κ N s Θ) := by unfold level; infer_instance

@[simp] theorem twist_level : twist t (G.level κ N s Θ) = G.level κ N s (t + Θ) := by
  simp only [level, Hom.map_finsetInf, ← preact_twist]; simp [twist_twist]

@[gcongr] theorem level_mono {s'} (h : s' ⊆ s) (l : Θ' ≤ Θ) : G.level κ N s Θ ≤ G.level κ N s' Θ' :=
  Finset.le_inf fun _ m => (inf_le (h m)).trans (by gcongr)

variable [g : G.Good]

instance : Avoids E.all (sub (G.A c)) := ⟨by sites [g.off c]⟩

theorem preact_smul (c) : (E.op fun j => ((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ Q.len ε j • .id).submodulePreimage ((sub (G.A c)).pow κ) = (sub (G.A c)).pow κ := by
  let f : K.Map κ κ := E.op fun j => ((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ Q.len ε j • .id
  have k (A : K.Sub Unit) [Avoids E.all (sub A)] : f.act ((sub A).pow κ) = (sub A).pow κ := by
    rw [← E.mod_top, E.act_mod]; exact (E.mod_times _ (E.ratio_len g.pos.le)).trans (by simp)
  have : Avoids E.all (sub (⊤ : K.Sub Unit)) := ⟨by sites⟩
  have i : f.ker = ⊥ := f.injective_iff.1 ((f.injective_iff_surjective rfl).2 (f.surjective_iff.2 (by simpa using congrArg (span ·) (k ⊤))))
  nth_rw 1 [← k]; rw [preact_act, i]; simp

theorem cond_eq (c) : sub (G.cond κ c) = (G.val κ c).submodulePreimage ((sub (G.A c)).pow κ) := by
  obtain ⟨a, e⟩ := skolem.1 (g.prime.mono fun j => exists_valAt_rem (ζ := G.ζ c j) (e := Q.len ε j) (L := Nat.card κ * Q j) (Q := E.var.Q j))
  obtain ⟨b, e⟩ := skolem.1 e
  have le {a u v : E.Maps κ κ} (h : ∀ᶠ j in τ.𝒰, ∀ F, a j (u j F) = v j F) : (E.op u).submodulePreimage ((sub (G.A c)).pow κ) ≤ (E.op v).submodulePreimage ((sub (G.A c)).pow κ) := by
    rw [← E.op_congr (a := fun j => a j ∘ₗ u j) h, ← E.op_comp, preact_comp]; exact preact_mono _ (act_le_iff.1 (E.act_le ..))
  rw [cond, ← preact_sub, Lax.map_pow]; refine le_antisymm (le (e.mono fun _ h F => (h F).1)) ?_
  nth_rw 2 [← G.preact_smul c]; rw [← preact_comp, E.op_comp]; exact le (a := b) (e.mono fun _ h F => by rw [(h F).2]; rfl)

variable [Fintype γ] [Avoids E.all N]

instance : Avoids E.sites (G.level κ N s Θ) := by unfold level; infer_instance

instance : Avoids E.sites (sub (G.rel κ)) := by simp only [rel, Hom.map_finsetInf, cond_eq]; infer_instance

theorem rel_le_level : sub (G.rel κ) ≤ G.level κ N s Θ :=
  Finset.le_inf fun c _ => (sub_le_sub_iff_le.2 (inf_le (mem_univ c))).trans (by rw [cond_eq]; gcongr; exact le_sup_right)

omit g in
theorem pow_le_level : (twist Θ N).pow κ ≤ G.level κ N s Θ := Finset.le_inf fun _ _ => act_le_iff.1 ((E.act_le _ _).trans (by gcongr; exact le_sup_left))

theorem mod_le_level {U : E.PolynomialSubmodules κ} (z : 0 ≤ t) (h : ∀ c, ∀ᶠ j in τ.𝒰, ∀ F ∈ U j, ∃ w : E.Pol κ j,
    ((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ Q.len t j • w = ofOper (valAt (G.π j) (G.ζ c j) (Q.len ε j)) F) : E.mod U N ≤ G.level κ N s (t * E.unit) :=
  Finset.le_inf fun c _ => act_le_iff.1 <| (E.act_mod_le N (V := E.times (Q.len t) fun _ => ⊤) (by simpa [Plane.times] using h c)).trans <| by
    rw [E.mod_times N (E.ratio_len z), E.mod_top, Lax.map_pow]; gcongr; exact le_sup_left

variable [PolyClosed R] [Q.Linear]

theorem tail_le_level (z : 0 ≤ t) : tail 𝒜 κ t N ≤ G.level κ N s (t * E.unit) := E.mod_deep (κ := κ) N t ▸ G.mod_le_level N z fun c => g.prime.mono fun j o F m => by
  choose! q h using fun l (m : Q.len t j ≤ l) => pow_dvd_pow_of_dvd_of_le o.symm.dvd m
  use ofOper (· %ₘ (X - C (G.ζ c j)) ^ Q.len ε j) fun l => q l.1 • F l
  ext u : 1; simp only [ofOper, Pi.smul_apply, ofMatrix_apply, Matrix.of_apply, Finset.smul_sum, smul_smul]; congr 1 with l : 1
  obtain k | k := lt_or_ge l.1 (Q.len t j); simp [mem_deep.1 m l k]
  rw [valAt_apply, X_pow_comp, mul_pow, ← C_pow, ← smul_eq_C_mul, smul_modByMonic, coeff_smul, h l k, smul_eq_mul]; congr 1; ring

theorem cut_val (c) : (𝒜.cut κ ε).comp (G.val κ c) = G.val κ c := by
  rw [E.cut_eq, E.op_comp]; refine E.op_congr (.of_forall fun j F => funext fun l => ?_)
  rw [LinearMap.comp_apply, cut_apply, ite_eq_left_iff]; intro h
  simp [ofOper, valAt_apply, (degree_lt_iff_coeff_zero ..).1 (degree_mod_lt _ (G.ζ c j) _) _ (not_lt.1 h)]

theorem le_act (m : c ∉ s) (l : (#s + 1) * ε ≤ t) (l' : t ≤ Nat.card κ) : (𝒜.cut κ ε).act ((twist (t * E.unit) N).pow κ) ≤
    (G.val κ c).act (N.pow κ ⊓ G.level κ N univ (t * E.unit) ⊓ s.inf fun c => sub (G.cond κ c)) := by
  have p := g.pos.le; have z : 0 ≤ t := le_trans (by positivity) l
  let v (c) : E.Maps κ κ := fun j => ofOper (valAt (G.π j) (G.ζ c j) (Q.len ε j))
  let U : E.PolynomialSubmodules κ := fun j => (⨅ c, (E.times (Q.len t) (fun _ => ⊤) j).comap (v c j)) ⊓ s.inf fun c => (v c j).ker
  refine le_trans ?_ (act_mono _ (le_inf (le_inf (E.mod_le N (U := U)) (G.mod_le_level N z ?_)) (Finset.le_inf fun c m => ?_)))
  rotate_left
  · simp +contextual [U, v, Plane.times]
  · rw [cond_eq]; exact E.mod_le_ker N (by exact .of_forall fun _ _ h => Submodule.mem_finsetInf.1 h.2 c m) _
  rw [← Lax.map_pow, act_twist, E.cut_eq, ← E.mod_range, ← E.mod_times N (E.ratio_len z), E.act_mod]; apply E.mod_mono
  filter_upwards [g.prime, s.eventually_all.2 fun _ k => g.apart (ne_of_mem_of_not_mem k m).symm] with j o h
  rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
  have le : #s * Q.len ε j + Q.len ε j ≤ Q.len t j := Nat.le_floor (by
    unfold Width.len; push_cast; grw [Nat.floor_le (by positivity), ← l]; linarith)
  obtain ⟨F', a, b, d⟩ := exists_lagrange o h le (le.trans (Nat.floor_le_of_le (by push_cast; gcongr))) F
  exact ⟨F', by simpa [U, v, Plane.times, d], a⟩

theorem level_le (l : Fintype.card γ * ε ≤ t) (l' : t ≤ Nat.card κ) : G.level κ N univ (Θ + t * E.unit) ≤ (twist Θ N).pow κ ⊔ sub (G.rel κ) := by
  have (s : Finset γ) : G.level κ N univ (t * E.unit) ≤ N.pow κ ⊓ G.level κ N univ (t * E.unit) ⊔ s.inf fun c => sub (G.cond κ c) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons c s m ih =>
      have le := G.le_act N m (le_trans (by have := g.pos; gcongr; exact mod_cast card_lt_univ_of_notMem m) l) l'
      have : (G.val κ c).act (G.level κ N univ (t * E.unit)) ≤
          (G.val κ c).act (N.pow κ ⊓ G.level κ N univ (t * E.unit) ⊓ s.inf fun c => sub (G.cond κ c)) ⊔ (sub (G.A c)).pow κ := by
        refine le_trans ?_ (sup_le_sup le (E.cut_eq (κ := κ) ε ▸ E.act_le _ _ : (𝒜.cut κ ε).act ((sub (G.A c)).pow κ) ≤ _))
        nth_rw 1 [← G.cut_val c]; rw [act_comp, ← act_sup, ← Lin.Sub.pow_sup]; exact act_mono _ (act_le_iff.2 (inf_le (mem_univ c)))
      intro x h
      obtain ⟨y, a, z, b, rfl⟩ := Lin.Sub.mem_sup.1 (ih h); have l := (Lin.Sub.mem_inf.1 a).2
      obtain ⟨_, u, v, k, e⟩ := Lin.Sub.mem_sup.1 (this ((mem_act _).2 ⟨z, (add_mem_cancel_left l).1 h, rfl⟩))
      obtain ⟨y', q, rfl⟩ := (mem_act _).1 u; replace u := Lin.Sub.mem_inf.1 q
      refine Lin.Sub.mem_sup.2 ⟨_, add_mem a u.1, z - y', ?_, by abel⟩
      rw [inf_cons, cond_eq]; exact Lin.Sub.mem_inf.2 ⟨(mem_preact _).2 (by rwa [map_sub, ← e, add_sub_cancel_left]), sub_mem b u.2⟩
  simpa [rel] using twist_le_twist (le_refl Θ) ((this univ).trans (sup_le_sup_right inf_le_left _))

theorem le_len_level' [Bounded N] [Full N] {σ δ : ℝ} (h : ∀ c, rk (G.A c) ≤ 1 - σ) (p : 0 ≤ δ) (l : #s * ε ≤ t) (l' : t ≤ Nat.card κ) :
    #s * ε * δ * σ ≤ len (N.pow κ ⊓ G.level κ N univ (t * E.unit)) (G.level κ N s (δ + t * E.unit)) := by
  induction s using Finset.cons_induction with
  | empty => simp [len_nonneg]
  | cons c s m ih =>
    have z := g.pos; rw [card_cons] at l ⊢; push_cast at l ⊢
    have (Y : K.Mod Unit) [h : Avoids E.all Y] : Avoids 𝒜.sites Y := ⟨Lies.mono h.1 (by simp [Plane.all])⟩
    have e := len_pow_inf (𝒜.on_polys (κ := κ) (v := ε)) (twist (t * E.unit) N) (twist (δ + t * E.unit) N ⊔ sub (G.A c))
    have k := len_twist_eq_fibreRank (twist (t * E.unit) N ⊔ sub (G.A c)) p
    rw [Hom.map_sup, twist_sub, twist_twist, len_sup_of_le le_sup_right, fibreRank_sup_sub _ _, span_twist,
      show span N = ⊤ by simpa using (Full.out (Y := N)).span_le] at k
    rw [k, 𝒜.rk_polys z.le (by nlinarith [(#s).cast_nonneg (α := ℝ)]), show exc ⊤ (G.A c) = 1 - rk (G.A c) by simp [exc]] at e
    rw [level.eq_1 κ N G (cons ..), inf_cons, inf_comm _ (s.inf _), len_inf_eq _ (s.inf _) _ within_of_full, len_preact within_of_full]
    refine le_trans (by linear_combination ε * δ * h c) (add_le_add (ih (by linarith)) (e.ge.trans (len_mono_left (le_trans ?_ ((G.le_act N m l l').trans ?_)) _)))
    · intro x k; have := k.2; rw [Acts.polys, ← act_sub] at this; obtain ⟨y, -, rfl⟩ := (mem_act _).1 this
      refine (mem_act _).2 ⟨_, k.1, ?_⟩
      rw [← Lin.Map.comp_apply, ← Hom.onMap_comp, E.cut_eq, E.op_comp]; congr 2; exact E.op_congr (by simp +contextual [funext_iff, cut_apply])
    gcongr with c; rw [cond_eq]; gcongr; exact le_sup_right

theorem le_len_level [Bounded N] [Full N] {σ δ : ℝ} (h : ∀ c, rk (G.A c) = 1 - σ) (p : 0 ≤ δ) (l : #s * ε ≤ t) (l' : t ≤ Nat.card κ) :
    #s * ε * δ * σ ≤ len (N.pow κ ⊓ G.level κ N univ (t * E.unit)) (G.level κ N s (δ + t * E.unit)) := G.le_len_level' N (h · |>.le) p l l'

end Disc

variable (κ) in
abbrev Mesh.level (G : Mesh E ρ γ n ε) (s : Finset γ) (Θ : ℝ) : ρ → K.Mod κ := fun r => (G.disc r).level κ N s Θ

instance (G : Mesh E ρ γ n ε) [g : G.Good] (r c) : Avoids E.all (sub (G.A r c)) := ⟨by sites [g.off r c]⟩

theorem Mesh.van_level (G : Mesh E ρ γ n ε) (s C) : G.van s (G.level κ N C Θ) = C.inf fun c => G.van s (G.level κ N {c} Θ) := by
  simp only [van, Disc.level, preact_finsetInf, inf_singleton]; exact Finset.inf_comm ..

end RankTwoForms.Component.JetRanks
