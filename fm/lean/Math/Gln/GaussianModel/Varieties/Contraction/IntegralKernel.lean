import Gln.GaussianModel.Varieties.Contraction.FreeResolution

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function TensorProduct Local Local.Value
open Jets (rlen Idx loss)

attribute [local irreducible] Value.eval Value.map Mod.tensAct Value.sub Value.part Value.mark Layout.Kernel.value Layout.Kernel.part Layout.Kernel.δ koszulHomologyLength₄ rlen

variable {A Λ α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] [Fintype α] {S T : Blocks} {z : G.O}

theorem Split.map {M M' σ τ : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] {C : Subring (End Λ M)} {N x y c f g}
    (s : Split (σ := σ) (σ' := τ) C N x y c f g) (φ : C →+* End Λ M') (N' : ℕ → Deg → Submodule Λ M')
    (h : ∀ (u : C) p q a b, a.2.2 = b.2.2 → (∀ m ∈ N p a, u.1 m ∈ N q b) → ∀ m ∈ N' p a, φ u m ∈ N' q b) (k : ∀ (u : C) a, N 1 a ≤ u.1.ker → N' 1 a ≤ (φ u).ker) :
    Split φ.range N' (φ ⟨_, s.mx ·⟩) (φ ⟨_, s.my ·⟩) c (φ ⟨f, s.mf⟩) (φ ⟨g, s.mg⟩) := by
  have sh {u : C} {p q} {d : Deg} (s : Shifts (N p) (N q) d u.1) (e : d.2.2 = 0) : Shifts (N' p) (N' q) d (φ u) :=
    fun a b m n r => h u p q a b (by simp [← r, e]) (fun _ m => s m r) m n
  have cm {u v : C} (h : Commute u.1 v.1) : Commute (φ u) (φ v) := .map (Subtype.ext h : u * v = v * u) φ
  refine ⟨fun p => ⟨fun j => sh ((s.X p).mem j) rfl, fun i j => cm ((s.X p).comm i j)⟩, fun p => ⟨fun j => sh ((s.Y p).mem j) rfl, fun i j => cm ((s.Y p).comm i j)⟩,
    Set.forall_mem_range.2 fun u i => cm (s.cx u u.2 i), Set.forall_mem_range.2 fun u i => cm (s.cy u u.2 i),
    fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, sh s.left rfl, sh s.right rfl, (φ.map_mul ..).symm.trans ((congrArg φ (Subtype.ext s.zero)).trans φ.map_zero), fun i j => ?_⟩
  obtain ⟨u, m, v, n, a, b, e⟩ := s.out i j
  refine ⟨φ ⟨u, m⟩, ⟨_, rfl⟩, φ ⟨v, n⟩, ⟨_, rfl⟩, sh a (by simp), sh b (by simp), fun a => ?_⟩
  simp only [← map_mul, ← map_pow, ← map_add, ← map_sub]; exact k _ a (e a)

namespace Layout
variable (L : Layout S G) (X : Variety A) [e : Embedded X S] (L' : Layout T G) (Y : Variety A) [e' : Embedded Y T] {Q Q' : G.Value Λ}

variable (α) in
def lift (f : Q →ₗ[Λ] Q') : (α → L.sec X Q) →ₗ[Λ] α → L.sec X Q' := (Q.map _ _ _ Q' f).compLeft α

theorem eval_lift {f} (h : Q.Hom Q' f) (l s) (a : α) : Q'.eval l (L.lift α X f s a) = f (Q.eval l (s a)) := h.eval ..

theorem hom_map {f} (h : Q.Hom Q' f) : (L.sec X Q).Hom (L.sec X Q') (Q.map _ _ _ Q' f) := ⟨h.tens, fun a k => by
  simp only [Mod.map_ker]
  exact (Mod.Hom.tens (M := Q.toMod) (M' := Q'.toMod) ⟨h, fun {𝔣} _ _ _ _ _ => h.mat 𝔣 _⟩).act ((Bounds.right ..).adm a) (k.map _)⟩

theorem hom_lift {f} (h : Q.Hom Q' f) : ((L.sec X Q).pi α).Hom ((L.sec X Q').pi α) (L.lift α X f) :=
  ⟨fun x _ => funext fun _ => h.tens x _, fun a k _ => funext fun _ => (L.hom_map X h).act a k _⟩

variable {L X} in
theorem lift_mem {J : Type} {f} (h : Q.Linear Q' f) {x : J → Submodule Λ Q} {x' : J → Submodule Λ Q'} {m : J → S.Mark} {W N N' c s}
    (n : s ∈ (L.sec X Q).sol (fun j => L.mark X Q (x j) (m j)) W (L.top X Q N c)) (hx : ∀ j, ∀ q ∈ x j, f q ∈ x' j)
    (k : ∀ a l, Q.eval l (s a) ∈ N → f (Q.eval l (s a)) ∈ N') : L.lift α X f s ∈ (L.sec X Q').sol (fun j => L.mark X Q' (x' j) (m j)) W (L.top X Q' N' c) :=
  sol_map (Q := (L.sec X Q).toValue) (Q' := (L.sec X Q').toValue) (Q.map _ _ _ Q' f) (fun _ _ _ => h.tens _) (fun _ _ => mark_map h.hom (hx _))
    (fun a => top_map h.hom ((mem_sol.1 n).1 a) fun l => k _ _ (mem_sub.1 ((mem_sol.1 n).1 a).1 l)) n

variable {L X} in
theorem top_inf_ker {f} (h : Q.Hom Q' f) (N c) : L.top X Q N c ⊓ (Q.map _ _ _ Q' f).ker = L.top X Q (N ⊓ f.ker) c := h.inf_ker N _

variable {L X} in
theorem sol_inf_ker {J : Type} {f} (h : Q.Hom Q' f) (x : J → _) (W N c) :
    (L.sec X Q).sol x W (L.top X Q N c) ⊓ (L.lift α X f).ker = (L.sec X Q).sol x W (L.top X Q (N ⊓ f.ker) c) := by
  rw [← top_inf_ker h]
  exact le_antisymm (fun s m => ⟨fun a _ => ⟨m.1.1 a trivial, congrFun m.2 a⟩, m.1.2⟩) fun s m => ⟨⟨fun a _ => (m.1 a trivial).1, m.2⟩, funext fun a => (m.1 a trivial).2⟩

variable (W : Problem (S.prod T) G.Coef α)

def Steady (z : G.O) (a b : ℤ) (D ρ : ℝ) : Prop := ∃ r ∈ Set.Icc 0 D, ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : G.Value Λ) (N), Q.Fine z N →
  |rlen Λ (L.sol₂ X Q N L' Y W a b) - r * rlen Λ N| ≤ ρ * rlen Λ N ∧
    defect (fun j => (L.axis₂ X Q L' Y ((S.prod T).axis j)).compLeft α) (fun g => L.sol₂ X Q N L' Y W (a + g) (b + g)) 0 ≤ ρ * rlen Λ N

structure Tame (z : G.O) (M : G.Mod Λ (L.integral X)) (N : ℤ → Submodule Λ M) (n : ℕ) (a b : ℤ) (s δ D ρ : ℝ) : Prop where
  sheaf : L.Sheaf X z M N
  nonneg : 0 ≤ ρ
  steady (a' b') : |a' - a| ≤ n → |b' - b| ≤ n → L.Steady X L' Y W z a' b' D ρ
  small (a') : |a' - a| ≤ n → rlen Λ (N a') ≤ s ∧ L.degreeDefect X M N a' ≤ δ

variable [Jets.Base X] [Jets.Base Y] [Central z]

theorem graded_sol₂ {N} (h : Q.Fine z N) (a) : L'.Graded Y z ((L.sec₂ X Q L' Y).pi α) (L.sol₂ X Q N L' Y W a) :=
  graded_sol (fine_top h a) (fun _ => whole_mark whole_bot _) _ W

variable (Λ α z) in
structure Double where
  sub (Q : G.Value Λ) : Submodule Λ Q → ℤ → ℚ → Submodule Λ ((L.sec₂ X Q L' Y).pi α)
  graded : ∀ {Q : G.Value Λ} {N}, Q.Fine z N → ∀ a, L'.Graded Y z _ (sub Q N a)
  le : ∀ {Q N a c s}, s ∈ sub Q N a c → ∀ i, s i ∈ L'.top Y (L.sec X Q).toValue (L.top X Q N a) c
  map : ∀ {Q Q' : G.Value Λ} {f N N' a c s}, Q.Linear Q' f → s ∈ sub Q N a c → (∀ i l' l, f (Q.eval l ((L.sec X Q).eval l' (s i))) ∈ N') →
    L'.lift α Y (Q := (L.sec X Q).toValue) (Q' := (L.sec X Q').toValue) (Q.map _ _ _ Q' f) s ∈ sub Q' N' a c
  ops : ∀ {tw c C} (K : L.Kernel X tw c C) (M : G.Mod Λ _) {u : End Λ (L.sec X (K.value M))} {N N'} {a a' : ℤ} {c s}, K.IsOp M u →
    (∀ m ∈ L.top X _ N a, u m ∈ L.top X _ N' a') → s ∈ sub _ N a c → L'.lift α Y u s ∈ sub _ N' a' c

namespace Double
variable {L X L' Y} (F : Double Λ α z L X L' Y)

def ofProblem : Double Λ α z L X L' Y where
  sub Q N a := L.sol₂ X Q N L' Y W a
  graded f _ := L.graded_sol₂ X L' Y W f _
  le m := (mem_sol.1 m).1
  map {Q Q' _ _ _ _ _ _} o m n := lift_mem (Q := (L.sec X Q).toValue) (Q' := (L.sec X Q').toValue) o.tens m (fun _ _ => mark_map o.hom (by simp +contextual))
    fun a l' m => top_map o.hom m (n a l')
  ops K M _ _ _ _ _ _ _ u k m := lift_mem (Q := (L.sec X (K.value M)).toValue) (Q' := (L.sec X (K.value M)).toValue) u.local.1 m (fun _ => u.local.2 _) fun _ _ => k _

def Steady (a b : ℤ) (D ρ : ℝ) : Prop := ∃ r ∈ Set.Icc 0 D, ∀ (Q : G.Value Λ) (N), Q.Fine z N → |rlen Λ (F.sub Q N a b) - r * rlen Λ N| ≤ ρ * rlen Λ N ∧
  defect (fun j => (L.axis₂ X Q L' Y ((S.prod T).axis j)).compLeft α) (fun g => F.sub Q N (a + g) (b + g : ℤ)) 0 ≤ ρ * rlen Λ N

abbrev terms {tw c C} (K : L.Kernel X tw c C) (M : G.Mod Λ (L.integral X)) (N : ℤ → Submodule Λ M) (p : ℕ) (a a' : ℤ) := F.sub (K.value M) (K.part M (N (a + tw p)) p) (a' + tw p)

end Double

namespace Kernel
variable {L X} {tw : ℕ → ℤ} {c : ℕ} {C : ℕ → ℝ} (K : L.Kernel X tw c C) (M : G.Mod Λ (L.integral X)) (N : ℤ → Submodule Λ M)

variable (α) in
abbrev out := (L.sec₂ X (K.value M) L' Y).pi α

variable (α) in
def d (p : ℕ) : End Λ (K.out α L' Y M) := L'.lift α Y (K.δ M p)

abbrev sols (p : ℕ) (a a' : ℤ) : ℚ → Submodule Λ (K.out α L' Y M) := L.sol₂ X (K.value M) (K.part M (N (a + tw p)) p) L' Y W (a' + tw p : ℤ)

def conv (a : ℤ) (b : ℚ) : Submodule Λ (K.out α L' Y M) := K.sols L' Y W M N 1 a a b ⊓ (K.d α L' Y M 0).ker

variable {M N}

theorem graded_sols (h : L.Sheaf X z M N) (p a a') : L'.Graded Y z _ (K.sols L' Y W M N p a a') := L.graded_sol₂ X L' Y W (K.fine_part (h.fine _) p) _

theorem graded_conv (h : L.Sheaf X z M N) (a) : L'.Graded Y z _ (K.conv L' Y W M N a) :=
  (K.graded_sols L' Y W h ..).ker (L'.hom_lift Y (K.linear_δ M 0).hom)

omit [Jets.Base X] in
def _root_.GaussianVarieties.Contract.Layout.liftHom (R : Subring (End Λ Q)) (h : ∀ u : R, Q.Hom Q u.1) : R →+* End Λ (α → L'.sec Y Q) :=
  have k (u : R) := L'.eval_lift (α := α) Y (h u)
  .mk' ⟨⟨fun u => L'.lift α Y u.1, LinearMap.ext fun _ => funext fun _ => Tens.ext fun _ => k ..⟩,
    fun u v => LinearMap.ext fun _ => funext fun _ => Tens.ext fun _ => (k ..).trans (by simp [k])⟩
    fun u v => LinearMap.ext fun _ => funext fun _ => Tens.ext fun _ => (k ..).trans (by simp [k])

theorem split_double (F : Double Λ α z L X L' Y) (h : L.Sheaf X z M N) : ∃ R x y, Split R (fun p g => F.terms K M N p g.1 g.2.1 g.2.2) x y c (K.d α L' Y M 1) (K.d α L' Y M 0) ∧
    (∀ u ∈ R, ∀ k, Commute u (L'.axes Y (K.out α L' Y M) k)) ∧
    (∀ j l l' s a, (K.value M).eval l ((L.sec X (K.value M)).eval l' (x j s a)) = K.axis M j ((K.value M).eval l ((L.sec X (K.value M)).eval l' (s a)))) ∧
    ∀ t, ∃ (i : Fin (S.width + 1)) (k : _), (L.axis₂ X (K.value M) L' Y t).compLeft α = y i * L'.axes Y (K.out α L' Y M) k := by
  obtain ⟨R, x, s, ex, loc, ops⟩ := K.exists_split h 0
  have lin (u : R) := (loc u u.2).1
  simp only [Nat.zero_add] at s
  refine ⟨_, _, _, s.map (L'.liftHom Y R fun u => (lin u).hom) _ (fun u p q a b r k m n => ?_) fun u a k m n => funext fun b => Tens.ext fun l => ?_,
    ?_, fun j l l' m a => ?_, fun t => ?_⟩
  · rw [← r]
    exact F.ops K M (ops u.2) k n
  · exact ((lin u).hom.eval ..).trans (.trans (k (mem_sub.1 (F.le n b).1 l)) (map_zero _).symm)
  · rintro _ ⟨u, rfl⟩ k
    exact LinearMap.ext ((L'.hom_lift (α := α) Y (lin u).hom).smul (L'.has_axis' Y k))
  · exact (congrArg _ ((lin ⟨_, s.mx j⟩).hom.eval ..)).trans (ex ..)
  · obtain ⟨i, a⟩ := S.axis_surjective (t <| .inl ·)
    obtain ⟨k, b⟩ := T.axis_surjective (t <| .inr ·)
    exact ⟨i, k, by rw [axis₂, ← a, ← b]; rfl⟩

omit [Central z] [Fintype α] [BigLength Λ] in
set_option maxHeartbeats 400000 in
variable (X tw c C) in
theorem exists_double : ∃ (n : ℕ) (B : ℝ), 0 < B ∧ ∀ {G : Local A} {z : G.O} [Central z] {L : Layout S G} {L' : Layout T G} (K : L.Kernel X tw c C) {Λ α : Type} [Ring Λ] [BigLength Λ]
    [Fintype α] (F : Double Λ α z L X L' Y) {M : G.Mod Λ _} {N} {a b : ℤ} {s δ D ρ}, L.Sheaf X z M N → 0 ≤ ρ → (∀ a' b' : ℤ, |a' - a| ≤ n → |b' - b| ≤ n → F.Steady a' b' D ρ) →
    (∀ a' : ℤ, |a' - a| ≤ n → rlen Λ (N a') ≤ s ∧ L.degreeDefect X M N a' ≤ δ) → letI P (b : ℤ) := F.terms K M N 1 a a b ⊓ (K.d α L' Y M 0).ker
    rlen Λ (P b) ≤ B * ((D + ρ) * s) ∧ L'.degreeDefect Y _ P b ≤ B * (ρ * s + D * δ) ∧ exc (P b) ((F.terms K M N 2 a a b).map (K.d α L' Y M 1)) ≤ B * (ρ * s + D * δ) := by
  obtain ⟨K₁, p₁, h₁⟩ := Split.exists_exact (Fin (S.width + 1)) (Fin (S.width + 1)) c
  obtain ⟨K₂, p₂, h₂⟩ := Split.exists_regular (Fin (S.width + 1)) (Fin (S.width + 1)) (Fin (T.width + 1)) c
  obtain ⟨r, hr⟩ := exists_nat_ge (K₁ + K₂)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, ∀ p ≤ 2, |tw p| ≤ t := ⟨(tw 0).natAbs + (tw 1).natAbs + (tw 2).natAbs, fun p l => by interval_cases p <;> grind⟩
  obtain ⟨E, pE, hE⟩ : ∃ E > 0, ∀ p ≤ 2, C p ≤ E := ⟨1 ⊔ C 0 ⊔ C 1 ⊔ C 2, by simp, fun p l => by interval_cases p <;> simp⟩
  have := Jets.loss_pos (σ := Fin ((S.prod T).width + 1)) 1
  let J := (loss (Fin ((S.prod T).width + 1)) 1 + 3) * (2 ^ (S.width + 1) + 2 ^ (T.width + 1)) + 1
  have pJ : 0 < J := by positivity
  refine ⟨r + t + (S.prod T).width + S.width + T.width + 2, (K₁ + K₂) * J * E + E, by positivity, @fun G z _ L L' K Λ α _ _ _ F M N a b s δ D ρ h ρ0 st sm => ?_⟩
  have gr p a a' : L'.Graded Y z _ (F.terms K M N p a a') := F.graded (K.fine_part (h.fine _) p) _
  obtain ⟨R, x, y, sp, cz, ex, ey⟩ := K.split_double L' Y F h
  have := fun p a a' => (gr p a a').fin
  have := fun a => (h.fine a).fin
  have ax := h.axes
  have s0 := realLength_nonneg.trans (sm a (by simp; positivity)).1
  have δ0 := ax.nonneg.trans (sm a (by simp; positivity)).2
  have D0 := Set.nonempty_Icc.1 ⟨_, (st a b (by simp; positivity) (by simp; positivity)).choose_spec.1⟩
  have len p (l : p ≤ 2) a' (k : |a' - a| ≤ (r + t + (S.prod T).width + S.width + T.width + 2 : ℕ)) : rlen Λ (K.part M (N a') p) ≤ E * s := by
    obtain ⟨r, m, q⟩ := K.exists_ratio (Λ := Λ) (z := z) p
    exact (q (h.fine _)).trans_le (mul_le_mul (m.2.trans (hE p l)) (sm a' k).1 realLength_nonneg pE.le)
  let P p (g : Deg) := F.terms K M N p g.1 g.2.1 g.2.2
  have Z p : Axes (P p) (L'.axes Y (K.out α L' Y M)) fun _ => (0, 0, 1) :=
    ⟨fun j g _ _ m q => by simpa [← q, P] using (gr p _ _).axes.mem j m rfl, (gr p 0 0).axes.comm⟩
  have ball {g : Deg} {n : ℕ} (l : ‖g‖ ≤ n) : |g.1| ≤ n ∧ |g.2.1| ≤ n ∧ |g.2.2| ≤ n := by simp only [norm_prod_le_iff, Int.norm_eq_abs] at l; exact mod_cast l
  have reg p (l : p ≤ 2) : Reg (P p) x (1, 0, 0) (a, a, b) r (J * E * (ρ * s + D * δ)) ∧ Reg (P p) y (0, 1, 0) (a, a, b) r (J * E * (ρ * s + D * δ)) ∧
      Reg (P p) (L'.axes Y (K.out α L' Y M)) (0, 0, 1) (a, a, b) r (J * E * (ρ * s + D * δ)) := by
    replace ht := ht p l
    choose i k eq using fun t => ey ((S.prod T).axis t)
    have sg := (sp.Y p).segre (Z p) fun j => cz _ (sp.my j)
    have B : Axes (P p) (fun t => y (i t) * L'.axes Y (K.out α L' Y M) (k t)) fun _ => (0, 1, 1) := ⟨fun _ => sg.mem (_, _), fun _ _ => sg.comm (_, _) (_, _)⟩
    have seg : Reg (P p) (fun t => y (i t) * L'.axes Y (K.out α L' Y M) (k t)) (0, 1, 1) (a, a, b) (r + (S.prod T).width + S.width + T.width + 2 : ℕ) (ρ * (E * s)) := fun g n => by
      replace n := ball n
      obtain ⟨_, -, q⟩ := st (a + g.2.1 + tw p) (b + g.2.2) (by simp only [abs_le] at n ht ⊢; omega) (by simp only [abs_le] at n ht ⊢; omega)
      simp only [← eq]
      exact (eq_defect fun n => by simp [P, Double.terms, add_right_comm]).trans_le ((q _ _ (K.fine_part (h.fine (a + g.1 + tw p)) p)).2.trans
        (mul_le_mul_of_nonneg_left (len p l _ (by simp only [abs_le] at n ht ⊢; omega)) ρ0))
    refine ⟨fun g n => ?_, fun g n => ?_, fun g n => ?_⟩
    · replace n := ball n
      obtain ⟨u, m, q⟩ := st (a + g.2.1 + tw p) (b + g.2.2) (by simp only [abs_le] at n ht ⊢; omega) (by simp only [abs_le] at n ht ⊢; omega)
      refine (defect_congr₂ fun n => by simp [P, Double.terms, add_right_comm]).trans_le ((defect_le_of_near (r := u) (fun Q N => F.sub Q N _ _)
        (fun Q (k : _ × _ × α) => Q.eval k.1 ∘ₗ (L.sec X Q).eval k.2.1 ∘ₗ .proj k.2.2) (fun _ _ e => funext fun a => Tens.ext fun l' => Tens.ext fun l => e (l, l', a))
        (fun _ _ m k => mem_sub.1 (mem_sub.1 (F.le m _).1 _).1 _) (fun Q Q' f _ _ o v m n => ?_) ρ0
        (fun Q N f => ⟨(F.graded f _).fin _, (q Q N f).1⟩) (fun a => K.fine_part (h.fine a) p)
        (K.linear_axis M) (fun j _ _ => ex j ..) (fun _ => 1) (a + g.1 + tw p)).trans ?_)
      · exact ⟨_, F.map o m fun a l' l => n (l, l', a), fun k => (congrArg _ (o.tens.hom.eval ..)).trans (o.hom.eval ..)⟩
      have := fun a => (K.fine_part (h.fine a) p).fin
      rw [realLength_pi]
      refine (add_le_add (mul_le_mul_of_nonneg m.2 ((K.dfc_part_le_degreeDefect h p _).trans (mul_le_mul (hE p l) (sm _ (by simp only [abs_le] at n ht ⊢; omega)).2 ax.nonneg pE.le)) m.1 (by positivity))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun U _ => len p l _ (by
          have := U.card_le_univ; simp [abs_le] at this n ht ⊢; omega)) (by positivity))).trans (sub_nonneg.1 ?_)
      simp [J, -sub_nonneg]; ring_nf; positivity
    · refine (defect_le_of_dvd B (sp.Y p) (by simp) (by simp) (fun t j => ((sp.Y p).comm ..).mul_left (cz _ (sp.my j) _).symm)
        (fun t => ⟨i t, _, (Z p).mem (k t), cz _ (sp.my _) _, fun _ => (cz _ (sp.my _) _).symm.mul_right ((Z p).comm ..), fun j => (cz _ (sp.my j) _).symm⟩)
        (seg.move g (by grw [n]; norm_cast; simp; omega))).trans (sub_nonneg.1 ?_)
      simp [J, -sub_nonneg]; ring_nf; positivity
    · refine (defect_le_of_dvd B (Z p) (by simp) (by simp) (fun t j => (cz _ (sp.my _) _).mul_left ((Z p).comm ..))
        (fun t => ⟨k t, _, (sp.Y p).mem (i t), rfl, fun _ => ((sp.Y p).comm ..).mul_right (cz _ (sp.my _) _), cz _ (sp.my _)⟩)
        (seg.move g (by grw [n]; norm_cast; simp; omega))).trans (sub_nonneg.1 ?_)
      simp [J, -sub_nonneg]; ring_nf; positivity
  have r₁ : K₁ ≤ r := by linarith only [hr, p₂]
  have r₂ : K₂ ≤ r := by linarith only [hr, p₁]
  clear_value J
  replace h₁ := h₁ (a := (a, a, b)) sp fun p l => ⟨(reg p l).1.mono r₁ le_rfl, (reg p l).2.1.mono r₁ le_rfl⟩
  replace h₂ := h₂ (a := (a, a, b)) sp Z cz fun p l => ⟨(reg p l).1.mono r₂ le_rfl, (reg p l).2.1.mono r₂ le_rfl, (reg p l).2.2.mono r₂ le_rfl⟩
  rw [defect_congr₂ (N' := fun b : ℤ => F.terms K M N 1 a a b ⊓ (K.d α L' Y M 0).ker) (g' := b) (d' := 1) fun n => by simp] at h₂
  refine ⟨?_, h₂.trans (sub_nonneg.1 (by ring_nf; positivity)), h₁.trans (sub_nonneg.1 (by ring_nf; positivity))⟩
  replace ht := ht 1 (by simp)
  obtain ⟨u, m, q⟩ := st (a + tw 1) b (by simp only [abs_le] at ht ⊢; omega) (by simp only [abs_le] at ht ⊢; omega)
  refine (realLength_mono inf_le_left).trans ((sub_le_iff_le_add'.1 (le_of_abs_le (q _ _ (K.fine_part (h.fine _) 1)).1)).trans ?_)
  rw [← add_mul]
  exact (mul_le_mul (add_le_add m.2 le_rfl) (len 1 (by simp) _ (by simp only [abs_le] at ht ⊢; omega)) realLength_nonneg (by positivity)).trans (sub_nonneg.1 (by ring_nf; positivity))

omit [Central z] [Fintype α] [BigLength Λ] in
variable (X tw c C) in
theorem exists_conv : ∃ (n : ℕ) (B : ℝ), 0 < B ∧ ∀ {G : Local A} {z : G.O} [Central z] {L : Layout S G} {L' : Layout T G} (K : L.Kernel X tw c C) {Λ α : Type} [Ring Λ] [BigLength Λ]
    [Fintype α] {W : Problem _ _ α} {M : G.Mod Λ _} {N a b s δ D ρ}, L.Tame X L' Y W z M N n a b s δ D ρ → rlen Λ (K.conv L' Y W M N a b) ≤ B * ((D + ρ) * s) ∧
      L'.degreeDefect Y _ (K.conv L' Y W M N a ·) b ≤ B * (ρ * s + D * δ) ∧
      exc (K.conv L' Y W M N a b) ((K.sols L' Y W M N 2 a a b).map (K.d α L' Y M 1)) ≤ B * (ρ * s + D * δ) :=
  (exists_double X Y tw c C).imp fun _ => .imp fun _ => .imp_right @fun H _ _ _ _ _ K _ _ _ _ _ W _ _ _ _ _ _ _ _ t =>
    H K (.ofProblem W) t.1 t.2 (fun a b x y => (t.3 a b x y).imp fun _ => .imp_right fun h Q N => by simpa only [Double.ofProblem, Int.cast_add] using! h Q N) t.4

end Kernel
end Layout
end GaussianVarieties.Contract
