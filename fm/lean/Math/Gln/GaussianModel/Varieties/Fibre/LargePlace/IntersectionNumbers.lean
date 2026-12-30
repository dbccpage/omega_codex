import Gln.GaussianModel.Varieties.Fibre.LargePlace.FrobeniusPullback
import Gln.GaussianModel.Varieties.Fibre.LargePlace.Twist

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Contract MulOpposite
open Jets (rlen kos)

variable {A R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [OpField R] [Algebra Qbar R] {G : Local A} {V : Primes G}

variable (R V) in
structure Residue where
  (K Λ : NeumannAlg Qbar)
  pair : Pairing Qbar R K Λ
  χ : G.O →+* (Λ : Type)ᵐᵒᵖ
  ψ : commutant G →+* (K : Type)ᵐᵒᵖ
  right (x) : pair.right (ψ x).unop = (χ x).unop
  coef (r) : ∃ c : G.coefs, (χ c).unop = pair.left r
  sees : V.Sees ψ
  scalar (a : A) : (ψ (inside G .one fun _ => a • 1)).unop = algebraMap Qbar _ (algebraMap A _ a)
  field (j : V.I) : have := Fact.mk (V.prime j); ∃ _ : Algebra A (ZMod (V.p j)), IsResidue (ZMod (V.p j)) (V.p j : A)

theorem Probe.Raised.rlen_kernel_add_eq_twist {Λ : Type} [Ring Λ] [Algebra Qbar Λ] [Norm Λ] [Neumann Λ] {S : Blocks} {X : Variety A} [Embedded X S] [Jets.Base X] {T : Probe R X} {L : Layout S G}
    (U : T.Raised V L) {φ : R → Λ} (χ) (E : G.I → X.Mod) (g h : G.I → X.G) :
    rlen Λ (U.kernel φ χ L.frame E fun i => g i + h i) = rlen Λ (U.kernel φ χ L.frame (fun i => (E i).twist (h i)) g) := rfl

namespace Residue
variable (s : Residue R V) (𝔣 : G.Frame) [G.Has 𝔣] {S : Blocks} {X : Variety A} [e : Embedded X S] [Jets.Base X] {Z : Variety Qbar} [e' : Embedded Z S] [Z.IsSmooth]
  {x : ClassSpace Z R} {T : Probe R X} {E : V.I → X.Mod} {g : V.I → X.G} {L : Layout S G} {a b : ℕ}

theorem sees' : V.Sees (s.χ.comp (commutant G).subtype) := fun c h => unop_injective ((s.right _).symm.trans (by simp [s.sees c h]))

theorem largeCharacteristic_or_isEmpty : (s.sees.action 𝔣).HasLargeCharacteristic V.p ∨ ∃ j : V.I, IsEmpty (𝔣.w j.1) := or_iff_not_imp_right.2 fun n => ⟨V.prime, fun j a =>
  have := Fact.mk (V.prime j); have ⟨_, h⟩ := s.field j; (h.zero _).1 (by simp), s.sees.kills 𝔣,
  fun a q => (s.sees.op_lift 𝔣 (fun _ => a • 1) q).trans (by rw [Primes.inside_frame, s.scalar, ← Algebra.commutes, Algebra.smul_def]), fun j => Fintype.card_pos_iff.2 (not_isEmpty_iff.1 (n ⟨j, ·⟩))⟩

variable (L) in
theorem power (w) : (s.sees.action (L.power w)).HasLargeCharacteristic V.p := (s.largeCharacteristic_or_isEmpty _).resolve_right fun ⟨j, _⟩ =>
  (pow_pos (vol_pos (L.pos j.1)) _).ne' ((card_power L w j.1).symm.trans (by rw [Fintype.card_eq_zero, Nat.cast_zero]))

variable (L x E g) in
def value (w : List ℕ) : ℝ := ClassSpace.chi (ClassSpace.cap s.pair (.id Z) x ((s.power L w).cl Z fun i => (E i).twist (g i)))

theorem _root_.GaussianVarieties.Fibre.twist_twist (M : X.Mod) (g h) : (M.twist g).twist h = M.twist (h + g) := by unfold Mod.twist; congr 1; simp only [add_assoc]

variable (m : T.Measures X x) (room : Slow V.p fun i => g i - V.p i • e.unit T.start)
include m room

theorem rlen_kernel_eq_chi_cap (H : (s.sees.action 𝔣).HasLargeCharacteristic V.p) (big : Big V.p (size fun j : V.I => 𝔣.w j.1) E) :
    rlen s.Λ (T.kernel V.p (s.sees'.action 𝔣) E s.pair.left g) = ClassSpace.chi (ClassSpace.cap s.pair (.id Z) x (H.cl Z fun i => (E i).twist (g i))) := by
  have ext : (s.sees.action 𝔣).Extends s.pair (s.sees'.action 𝔣) := fun m q => by
    obtain ⟨n, k⟩ := V.exists_lift (P := fun i => Matrix (𝔣.w i) (𝔣.w i) A) m
    rw [s.sees.op _ k, s.sees'.op _ k, map_mul, s.right]; rfl
  have scalar (a : A) (q) : (s.sees'.action 𝔣).op (fun _ => a • 1) q = algebraMap A Qbar a • q := (s.sees'.op_lift 𝔣 (fun _ => a • 1) q).trans <|
    (congrArg _ (s.right _).symm).trans (by rw [Primes.inside_frame, s.scalar, AlgHom.commutes, ← Algebra.commutes, Algebra.smul_def])
  have := m s.pair H ⟨H.prime, H.fermat, s.sees'.kills _, scalar, H.pos⟩
    ext (by rw [Primes.Sees.filter, Primes.Sees.filter]) (big.twist room)
  rw [← ClassSpace.cap_twist, ← H.cl_twist] at this
  simp only [twist_twist, add_sub_cancel] at this
  refine .trans ?_ this
  change _ = rlen s.Λ (T.kernel V.p _ E s.pair.left fun i => V.p i • e.unit T.start + (g i - _))
  rw [show (fun i => V.p i • e.unit T.start + (g i - V.p i • e.unit T.start)) = g by simp]

theorem realLength_kernel {w} (big : Big V.p (size fun j : V.I => (L.power w).w j.1) E) : rlen s.Λ (T.kernel V.p (s.sees'.action (L.power w)) E s.pair.left g) = s.value x E g L w :=
  s.rlen_kernel_eq_chi_cap _ m room (s.power L w) big

variable (L) in
theorem gauge (w) : Gauge V.p (fun j => S.vol (L.u j.1 ·) ^ List.length w) (s.value x · g L w) V.filter := by
  have slow : Slow V.p g := by simpa using room.add (slow_prime T.start)
  simp only [← card_power]
  refine ⟨(s.power L w).sums_twist Z (ClassSpace.chi ∘L ClassSpace.cap s.pair (.id Z) x : ClassSpace Z s.K →L[ℝ] ℝ).1 slow, slow.imp fun c h => ⟨T.m, fun E y big le => ?_⟩⟩
  rw [← s.realLength_kernel m room big, abs_of_nonneg realLength_nonneg]
  exact T.realLength_le (s.power L w).pos (big.bounded slow) (by rw [Primes.Sees.filter]; exact le.mono fun i le => have ⟨v, z, l⟩ := h i; z ▸ le v l) _

omit room
variable (U : T.Raised V L) (scaled : Scaled V.p (L.u ·.1)) (start : ∀ k, T.start k ≤ b)
include scaled

omit m in
theorem _root_.GaussianVarieties.Fibre.big_line {c : ℕ} (h : ∀ j : V.I, e.GoodFrom X.O (c • e.unit (L.u j.1))) :
    Big V.p (fun j => S.vol (L.u j.1 ·)) fun j => X.O.twist (c • e.unit (L.u j.1)) := ⟨(nice_line <| h ·), fun d => (Jets.exists_basis X (d + c)).imp fun _ h j v l => by
  obtain ⟨_, B, l⟩ := h _ (L.pos j.1) (fun k => (v k + c * L.u j.1 k : ℕ)) fun k => mod_cast by nlinarith [l k, scaled.le j k]
  change (finrank A (X.deg (_ + _)) : ℝ) ≤ _
  rwa [← e.unit_times, ← e.unit_plus, show finrank A (X.deg (e.unit (v + c • L.u j.1))) = _ from finrank_eq_card_basis B]⟩

include start

omit m in
theorem slow : Slow V.p fun i => b • e.unit (L.u i.1) - V.p i • e.unit T.start := have ⟨c, ge⟩ := scaled.ge
  ⟨b * c, fun i => ⟨b • L.u i.1 - V.p i • T.start, eq_sub_of_add_eq <| by
    rw [← e.unit_times, ← e.unit_times, ← e.unit_plus]
    exact congrArg _ (funext fun k => Nat.sub_add_cancel ((mul_comm ..).trans_le (Nat.mul_le_mul (start k) (scaled.le i k)))),
    fun k => (Nat.sub_le ..).trans ((Nat.mul_le_mul_left b (ge i k)).trans (mul_assoc ..).ge)⟩⟩

theorem rlen_kernel_power_eq_value {w} {E : G.I → X.Mod} (n : ∀ i, Nice (E i)) (B : Bounded (L.power w).w fun i => (E i).deg (b • e.unit (L.u i)))
    (big : Big V.p (fun j => S.vol (L.u j.1 ·) ^ w.length) (E ·.1)) :
    rlen s.Λ (U.kernel s.pair.left s.χ (L.power w) E fun i => b • e.unit (L.u i)) = s.value x (E ·.1) (fun i => b • e.unit (L.u i.1)) L w :=
  (U.realLength_kernel s.χ s.sees' _ s.coef n (fun _ => e.smul_mem_cone ..) B).trans (s.realLength_kernel m (slow scaled start) (by simpa only [← card_power] using big))

set_option maxHeartbeats 600000 in
theorem degreeDefect_nonpos (line : ∀ i, e.GoodFrom X.O (a • e.unit (L.u i))) :
    L.degreeDefect X ((L.sec X (regular s.χ)).pi (Fin T.m)) (U.module s.pair.left s.χ ·) (b + a : ℕ) ≤ 0 := by
  let Q := regular s.χ; let θ := action Q L.frame; let σ := Finset (Fin (S.width + 1))
  let O (i) := X.O.twist (a • e.unit (L.u i))
  let δ (i) := totalD (O i) (e.axes (L.u i))
  let num (E) := U.kernel s.pair.left s.χ L.frame E fun i => b • e.unit (L.u i)
  have nice (i : G.I) : Nice (O i) := nice_line (line i)
  have seq (i : G.I) := (nice i).seq_total (e.axes (L.u i)) (e.unit_mem_cone _)
  have deg (n i) : forms L X (b + a + n : ℕ) i = ((O i).twist (n • e.unit (L.u i))).deg (b • e.unit (L.u i)) := (congr_fun (forms_nat ..) i).trans (congrArg X.deg (by module))
  have big (n : ℕ) := (big_line scaled (line ·.1)).twist ((scaled.slow X).smul n)
  choose C B using fun n : ℕ => funext (deg n) ▸ bounded_forms L X (b + a + n : ℕ)
  have bound : Bounded L.frame.w fun i => (Mod.ker (δ i)).deg (b • e.unit (L.u i)) := ⟨∑ t : σ, C #t, fun i => ((seq i).left.summand (e.smul_mem_cone ..)).mono <|
    le_trans (Nat.cast_le.2 ((seq i).finrank (e.smul_mem_cone ..)).1) <| by
      erw [finrank_deg_pi (fun t : σ => (nice i).twist (e.smul_mem_cone #t (L.u i))) (e.smul_mem_cone ..), Nat.cast_sum, sum_mul]; exact sum_le_sum fun t _ => (B #t i).le⟩
  have H := (s.largeCharacteristic_or_isEmpty L.frame).resolve_right fun ⟨j, _⟩ => (L.card_pos j.1).ne' Fintype.card_eq_zero
  simp only [← L.card] at big
  obtain ⟨μ, sums, val⟩ : ∃ μ : _ → ℝ, Sums (X := X) V.p (size fun j : V.I => L.frame.w j.1) μ ∧ ∀ E : G.I → X.Mod, (∀ i, Nice (E i)) →
      (Bounded L.frame.w fun i => (E i).deg (b • e.unit (L.u i))) → Big V.p (size fun j : V.I => L.frame.w j.1) (E ·.1) → rlen s.Λ (num E) = μ (E ·.1) :=
    ⟨_, H.sums_twist Z (ClassSpace.chi ∘L ClassSpace.cap s.pair (.id Z) x : ClassSpace Z s.K →L[ℝ] ℝ).1 ((scaled.slow X).smul b), fun E n B big =>
      (U.realLength_kernel s.χ s.sees' _ s.coef n (fun _ => e.smul_mem_cone ..) B).trans (s.rlen_kernel_eq_chi_cap _ m (slow scaled start) H big)⟩
  let N := Submodule.pi .univ fun t : σ => U.module s.pair.left s.χ (b + a + #t : ℕ)
  have : Central (0 : G.O) := ⟨.zero_left, map_zero _, fun _ _ => map_zero _⟩
  have := (U.graded s.χ s.coef (z := 0) (map_zero _)).fin
  have all : rlen s.Λ N = 2 * rlen s.Λ (num (Mod.ker <| δ ·)) := by
    rw [val _ (seq · |>.left) bound ((Big.pi fun t : σ => big #t).seq (seq ·.1)).1, two_mul, realLength_pi]
    refine .trans (sum_congr rfl fun t _ => ?_) ((sums.pi fun t : σ => big #t).symm.trans (sums (.pi fun t : σ => big #t) (seq ·.1)))
    refine .trans ?_ (val (fun i => (O i).twist (#t • e.unit (L.u i))) (fun i => (nice i).twist (e.smul_mem_cone ..)) ⟨_, B #t⟩ (big #t))
    rw [U.rlen_module_eq_rlen_kernel]
    rw [← U.rlen_kernel_add_eq_twist s.χ O, ← U.rlen_kernel_add_eq_twist s.χ fun _ => X.O]
    exact congrArg (fun g => rlen s.Λ (U.kernel s.pair.left s.χ L.frame (fun _ => X.O) g))
      (funext fun i => .trans (by simpa only [Int.cast_natCast, natCast_zsmul] using L.degree_int X (b + a + #t : ℕ) i) (show (b + a + #t) • e.unit (L.u i) = _ by module))
  let D := kos (L.axes X ((L.sec X Q).pi (Fin T.m)))
  suffices rlen s.Λ ↥(N ⊓ D.ker) ≤ rlen s.Λ (num (Mod.ker <| δ ·)) by
    rw [Layout.degreeDefect, koszulHomologyLength₄, show Contract.chains (fun n : ℤ => U.module s.pair.left s.χ n) (fun _ : Fin (S.width + 1) => 1) (b + a : ℕ) = N from
      congrArg (Submodule.pi _) (funext fun _ => congrArg (U.module _ _) (by simp))]
    linarith [rlen_eq_rlen_inf_ker_add_rlen_map N D]
  let f (t : σ) (i) : Mod.ker (δ i) →ₗ[X.A] X.O := .proj (φ := fun _ => X.A) t ∘ₗ (δ i).hom.ker.subtype
  let Φ : _ →ₗ[s.Λ] σ → Fin T.m → Fun A s.Λ L.frame.w _ := .pi fun t => (push s.Λ fun i => (f t i).restrictScalars A).compLeft (Fin T.m)
  have := θ.finLen L.card_pos moduleDim_self bound fun _ => le_rfl
  refine realLength_le <| .trans (moduleLength_le_of_injective ((((evals L X Q).compLeft _).compLeft σ).restrict (p := N ⊓ D.ker) (q := (num (Mod.ker <| δ ·)).map Φ) fun c k => ?_)
    fun _ _ z => Subtype.ext ((evals_injective L X Q).comp_left.comp_left congr(($z).1))) (moduleLength_map_le Φ _)
  have (l : Fin T.m) : ∃ y ∈ θ.span fun i => (Mod.ker (δ i)).deg (b • e.unit (L.u i)), ∀ t, push s.Λ (fun i => (f t i).restrictScalars A) y = evals L X Q (c t l) := by
    obtain ⟨y, mem, eq⟩ := θ.exists_pi fun t => (k.1 t trivial).1 l trivial
    obtain ⟨y, mem, rfl⟩ := (θ.map_span (E := fun i => (Mod.ker (δ i)).deg (b • e.unit (L.u i))) fun i => (δ i).hom.ker.subtype.restrictScalars A).ge <|
      θ.span_mono (by exact fun _ x k => ⟨⟨x, k.2⟩, k.1, rfl⟩) <| θ.mem_cycles nice (fun i => e.smul_mem_cone b (L.u i)) L.u (s := y)
      (θ.span_mono (by exact fun i _ k => Mod.mem_pi.2 fun t => (deg #t i).le (k t trivial)) mem) <| θ.pi_ext (P := fun _ => X.A) ((θ.map_span _).le ⟨_, mem, rfl⟩) fun t => by
        let g (j i) := Algebra.lsmul A A X.A ((e.axes (L.u i)).val j) ∘ₗ .proj (φ := fun _ : σ => X.A) (t.erase j)
        refine (θ.push_congr (f := fun i => .proj t ∘ₗ (δ i).hom.restrictScalars A) mem (.of_forall fun i x _ => (Koszul.d_apply _ x t).trans (by rw [Finset.sum_apply]; exact (LinearMap.sum_apply t (fun j => (Koszul.sign j t • g j) i) x).symm))).trans <|
          (θ.push_sum t (fun j => Koszul.sign j t • g j) mem).trans <| .trans ?_ (congr(evals L X Q ($(k.2) t l)).trans (map_zero _))
        simp only [D, Jets.kos_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]
        exact sum_congr rfl fun j _ => (map_zsmul (AddMonoidHom.mk' (push s.Λ · y) (θ.push_add · · mem)) _ (g j)).trans <| congrArg _ <|
          .symm ((evals_smul L Q (L.adm_whole X 1) (fun i => by simpa only [one_smul] using! (e.axes (L.u i)).mem j) _).trans (congrArg _ (eq (t.erase j)).symm))
    exact ⟨y, ‹_›, eq⟩
  choose y mem eq using this
  refine ⟨y, ⟨fun l _ => mem l, (Submodule.mem_iInf _).2 fun j => funext fun l => ?_⟩, funext₂ fun t l => eq l t⟩
  have out := T.op_mem (Probe.Raised.commutes s.χ L.frame s.coef) (U.mem j) mem l
  have cone (i : G.I) := add_mem (e.smul_mem_cone U.top (L.u i)) (e.smul_mem_cone b (L.u i))
  refine θ.span_bot.le <| θ.span_mono (by exact fun _ _ k => Subtype.ext k.2) <| θ.mem_of_push (fun i => exists_section ((δ i).hom.ker.subtype.restrictScalars A)
    ((seq i).middle.summand (cone i)) (Submodule.map_le_iff_le_comap.2 fun _ => id) fun r n x k ⟨v, _, z⟩ =>
      ⟨⟨x, (seq i).middle.flat (cone i) ((δ i).map_mem k) n (by rw [← (δ i).hom.map_smul_of_tower, ← z]; exact v.2)⟩, k, rfl⟩) out <|
    θ.pi_ext (P := fun _ => X.A) ((θ.map_span _).le ⟨_, out, rfl⟩) fun t => (T.op_push (f t) ..).symm.trans ?_
  exact (congrArg (T.op _ _ _ · l) (funext (eq · t))).trans congr($((Submodule.mem_iInf _).1 (k.1 t trivial).2 j) l)

set_option maxHeartbeats 400000 in
theorem meet_jets {N : G.I → ℕ} (hu : L.u = (N · • 1)) {𝒩 : Ultrafilter ℕ} (lim : Tendsto N G.filter 𝒩) (pos : ∀ i, 0 < N i) (roomy : Roomy X a) {E : Ord X} {M : G.I → X.Mod}
    (h : ∀ i, E.Models a (L.u i) (M i)) (nil : E.word = []) {w : List ℕ} (big : ∀ d ∈ w, 2 * a ≤ d) :
    Finsupp.linearCombination ℝ (L.meet X (regular s.χ) (U.module s.pair.left s.χ (b + a : ℕ)) (b + a)) ((w.map (Ord.jet 𝒩 1)).prod (.single E 1)) =
      s.value x (fun j => (jetsOf X (L.u j.1) a w).obj (M j.1)) (fun i => b • e.unit (L.u i.1)) L (0 :: w) * (∏ k, (S.factor k).d.factorial : ℝ) ^ w.length := by
  let W (n) (M : G.I → X.Mod) (r) := Big V.p (fun j => S.vol (L.u j.1 ·) ^ (n + 1)) (M ·.1) ∧
    ∀ w : List ℕ, w.length = n + 1 → r = s.value x (M ·.1) (fun i => b • e.unit (L.u i.1)) L w
  have gauge := s.gauge L m (slow scaled start)
  have val : Valuation L.u G.filter W := by
    refine ⟨fun q y z => ⟨(z.1.seq (q ·.1)).2, fun w l => ?_⟩, fun {k j E F r t C n} nice iso le lim y => ?_⟩
    · rw [y.2 w l, z.2 w l]; exact sub_eq_of_eq_add' ((gauge w).sums (l ▸ z.1) (q ·.1))
    have all : Big V.p (fun i => S.vol (L.u i.1 ·) ^ (k + j + 1)) fun i => .pi fun _ : Fin (n i.1) => E i.1 := y.1.copies (fun i => by simpa using le i.1) fun _ => by ring
    have big := (all.seq (E := (F ·.1)) (G := fun _ => .pi fun _ : Empty => X.O) fun i => .of (nice _).2 (all.nice i) (nice_pi nofun) (iso _).hom 0 (fun _ => rfl)
      (.of_exact (Mod.equiv (iso _)).injective (fun m => iff_of_true rfl ((Mod.equiv (iso _)).surjective m)) fun _ => ⟨0, funext nofun⟩)).1
    refine ⟨big, fun w l => ?_⟩
    obtain ⟨v, w, rfl, lv, rfl⟩ : ∃ v w', v ++ w' = w ∧ v.length = k + 1 ∧ w'.length = j := ⟨_, _, w.take_append_drop (k + 1), by simp; omega⟩
    obtain ⟨σ, eq⟩ := s.sees.exists_power L v w
    simp only [← card_power L w] at le lim
    refine .symm <| ((gauge _).sums.iso (l ▸ big) (l ▸ all) (iso ·.1)).trans <| ((gauge _).copies (ι := fun i : V.I => (L.power w).w i.1) y.1 (s.power L w).pos
      (fun _ => by rw [card_power, l]; ring) (le ·.1) (lim.comp V.tendsto) (ge_of_tendsto' lim fun _ => by positivity)).trans (congrArg _ (.trans ?_ (y.2 v lv).symm))
    have B : Big V.p (size fun j : V.I => (L.power v).w j.1) fun i => (E i.1).twist (b • e.unit (L.u i.1)) := by
      simpa only [← lv, ← card_power] using y.1.twist ((scaled.slow X).smul b)
    have := (s.power L v).cl_copies (Z := Z) (ι := fun i : V.I => (L.power w).w i.1) (s.power L (v ++ w)) σ eq B
    rw [value, value, ← this]
  have meet (E : Ord X) (M : G.I → X.Mod) (h : ∀ i, E.Models a (L.u i) (M i)) : W E.word.length M (L.meet X (regular s.χ) (U.module s.pair.left s.χ (b + a : ℕ)) (b + a) E) := by
    have eq := U.meet_eq s.χ s.coef (b := b) h
    choose ν h using h
    obtain ⟨⟨C, le⟩, D, -, size⟩ := exists_finrank_le E (b + a), exists_card_word X E.word
    have all := (big_line scaled fun j => roomy.line (L.pos j.1)).copies (fun j => size _ (L.pos j.1)) fun _ => pow_succ' ..
    have big : Big V.p (fun j => S.vol (L.u j.1 ·) ^ (E.word.length + 1)) (M ·.1) := ⟨(h ·.1 |>.nice), fun c => (all.le c).imp fun _ l j v k =>
      have := ((all.nice j).free (e.unit_mem_cone v)).1; have := ((all.nice j).free (e.unit_mem_cone v)).2
      le_trans (Nat.cast_le.2 (((ν j.1).part _).finrank_le_finrank_of_injective fun _ _ z => Subtype.ext ((h j.1).inj congr(($z).1)))) (l j v k)⟩
    refine ⟨big, fun w l => eq.trans <| (s.rlen_kernel_power_eq_value m U scaled start (w := 0 :: E.word) (h · |>.nice)
      ⟨C, fun i => ((h i).nice.summand (e.smul_mem_cone ..)).mono (by rw [← (h i).finrank, card_power]; exact le _ (L.pos i))⟩ big).trans ?_⟩
    have (w : List ℕ) : L.power w = L.frame.mul^[w.length] .one := w.rec rfl fun _ _ ih => by rw [List.length_cons, iterate_succ_apply', ← ih]
    have same {𝔣 𝔤 : G.Frame} [G.Has 𝔣] [G.Has 𝔤] (z : 𝔣 = 𝔤) (H : (s.sees.action 𝔣).HasLargeCharacteristic V.p) (H' : (s.sees.action 𝔤).HasLargeCharacteristic V.p) (E : V.I → X.Mod) : H.cl Z E = H'.cl Z E := by
      subst z; rfl
    rw [value, value, same (by rw [this, this w, l]; rfl) (s.power L (0 :: E.word)) (s.power L w)]
  generalize L.meet X (regular s.χ) (U.module s.pair.left s.χ (b + a : ℕ)) (b + a) = f at meet ⊢
  suffices W _ (fun i => (jetsOf X (L.u i) a w).obj (M i)) _ from (div_eq_iff (by positivity)).1 (this.2 (0 :: w) (by simp [nil] : _ = E.word.length + w.length + 1))
  clear_value W
  generalize L.u = u at val meet h hu ⊢
  subst hu
  exact val.jets lim pos (fun _ => one_pos) roomy _ (by simpa using meet) h big

end Residue
end GaussianVarieties.Fibre
