import Gln.GaussianModel.RationalPoints.Construction.Transport.LineSectionValues

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open LineBundle Lin.Sub Function
variable {k : Type} [Field k] [Ground k] {L : Lin} [Ranked L] [Module k L.M] [Linear k L] {ι F G : Type} [Finite ι] [Finite F] [Finite G]
  {t t' : Fin 2 → ℤ} {m n : ℕ+} {z : F → tors k} {ξ η : LineBundle (M k)} {r g δ K w : ℝ}

attribute [-simp] mem_torsion

variable (L) in
structure Adding where
  Fin : Class L
  deg {ι : Type} [Finite ι] : L.Sub ι → ℝ
  deg_pi {R ι : Type} [Fintype R] [Finite ι] {N : R → L.Sub ι} : (∀ r, Fin (N r)) → deg (pi N) = ∑ r, deg (N r)
  deg_reindex {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) {N : L.Sub ι} : Fin N → deg (N.reindex e) = deg N

omit [Ranked L] in
theorem Adding.deg_glue (D : Adding L) {R : Type} [Fintype R] (e : R × G ≃ F) {N : R → L.Sub (G × ι)} (h : ∀ r, D.Fin (N r)) :
    D.deg (glue e N) = ∑ r, D.deg (N r) := (D.deg_reindex _ (D.Fin.pi h)).trans (D.deg_pi h)

namespace Fibres
variable (W : Fibres k L ι)

abbrev bot (p : F → Torus k) : L.Sub (F × ι) := pi fun a => W.lo (p a)
abbrev top (p : F → Torus k) : L.Sub (F × ι) := pi fun a => W.hi (p a)

structure Has (P : Class L) (p : F → Torus k) (N : L.Sub (F × ι)) : Prop where
  mem : P N
  bot_le : W.bot p ≤ N
  le_top : N ≤ W.top p

def HasSectionUpperBound (t : Fin 2 → ℤ) (r g δ : ℝ) : Prop :=
  ∀ ⦃ω : Torus k⦄ ⦃ξ⦄ ⦃F : Type⦄ [Finite F] ⦃z : F → tors k⦄ ⦃N⦄, (∀ j, ω j ∈ tors k) → Injective z → W.Valued ω t ξ (z · = ·) N →
    exc N (W.bot fun a => along ω t (z a)) ≤ r * max (ξ.deg + g) 0 + δ

def Many (t : Fin 2 → ℤ) (r δ : ℝ) (D : Adding L) (K : ℝ) : Prop :=
  ∀ ⦃ω : Torus k⦄ ⦃ξ : LineBundle (M k)⦄ ⦃F : Type⦄ [Finite F] ⦃z : F → tors k⦄, (∀ j, ω j ∈ tors k) → Injective z → 100 ≤ ξ.deg → ξ.deg ≤ Nat.card F →
    ∃ N, W.Has D.Fin (fun a => along ω t (z a)) N ∧ W.Valued ω t ξ (z · = ·) N ∧ D.deg (W.bot fun a => along ω t (z a)) - D.deg N ≤ K ∧
      ∀ {G : Type} [Finite G] {f : G → F}, Injective f → Nat.card G ≤ ξ.deg → r * Nat.card G - δ ≤ exc (part f N) (W.bot fun b => along ω t (z (f b)))

def Surface (t t' : Fin 2 → ℤ) (r δ w : ℝ) (P : Class L) : Prop :=
  ∀ ⦃ω : Torus k⦄ ⦃ξ η : LineBundle (M k)⦄ ⦃F : Type⦄ [Finite F] ⦃z : F → tors k⦄, (∀ j, ω j ∈ tors k) → Injective z → 100 ≤ ξ.deg → 100 ≤ η.deg →
    ξ.deg + η.deg ≤ Nat.card F → ∃ N, W.Has P (fun p : F × F => along (along ω t (z p.1)) t' (z p.2)) N ∧
      r * (ξ.deg * η.deg) - δ * (ξ.deg + η.deg + w) ≤ exc N (W.bot fun p : F × F => along (along ω t (z p.1)) t' (z p.2)) ∧
      ∀ d ∈ ({(1, 0), (0, 1), (1, 1)} : Set (ℤ × ℤ)), ∀ u u' : tors k, W.Valued (along (along ω t u) t' u') (d.1 • t + d.2 • t')
        (pull (fun s : M k => d.1 • s + u) (by fun_prop) ξ * pull (fun s : M k => d.2 • s + u') (by fun_prop) η)
        (fun p s => z p.1 = d.1 • s + u ∧ z p.2 = d.2 • s + u') N

variable {W} {R : Type} [Fintype R] {e : R × G ≃ F} {p : F → Torus k} {q : R → G → Torus k}

omit [Ground k] [Ranked L] [Module k L.M] [Linear k L] in
theorem bot_eq_glue (h : ∀ r a, p (e (r, a)) = q r a) : W.bot p = glue e fun r => W.bot (q r) := by simp only [bot, ← h, glue_pi e fun a => W.lo (p a)]

omit [Ground k] [Ranked L] [Module k L.M] [Linear k L] in
theorem has_glue {P N} (h : ∀ r a, p (e (r, a)) = q r a) (s : ∀ r, W.Has P (q r) (N r)) : W.Has P p (glue e N) :=
  ⟨class_glue e P fun r => (s r).mem, (bot_eq_glue h).trans_le (glue_mono e fun r => (s r).bot_le),
    (glue_mono e fun r => (s r).le_top).trans (by simp only [top, ← h, glue_pi e fun a => W.hi (p a), le_rfl])⟩

end Fibres

structure Reach (m n : ℕ+) (z : F → tors k) : Prop where
  large : 10 ≤ (n : ℕ)
  le : torsion k n ≤ torsion k m
  exists_lift (a) : ∃ s : torsion k m, (n : ℕ) • s.1 = z a

namespace Reach
omit [Finite F]
variable (h : Reach m n z)

def base (a : F) : torsion k m := (h.exists_lift a).choose

omit [Ground k] in
@[simp] theorem smul_base (a) : (n : ℕ) • (h.base a).1 = z a := (h.exists_lift a).choose_spec

def lift (p : F × torsion k n) : tors k := ⟨h.base p.1 + p.2, add_mem (torsion_le m (h.base p.1).2) (torsion_le n p.2.2)⟩

@[simp] theorem smul_lift (p) : (n : ℕ) • (h.lift p).1 = z p.1 := by simp [lift, mem_torsion.1 p.2.2]

theorem exists_eq {a} {s : M k} (e : (n : ℕ) • s = z a) : ∃ l, h.lift (a, l) = s := ⟨⟨s - h.base a, by simp [mem_torsion, smul_sub, e]⟩, by simp [lift]⟩

include h in
theorem le_deg (pos : 0 < ξ.deg) : 100 ≤ (cover n ξ).deg := by
  have : (10 : ℤ) ≤ (n : ℕ) := mod_cast h.large
  rw [deg_cover]; nlinarith [show (100 : ℤ) ≤ (n : ℕ) ^ 2 by nlinarith]

theorem injective (i : Injective z) : Injective h.lift := fun p q e => by
  have : p.1 = q.1 := i (Subtype.ext (by rw [← h.smul_lift, e, smul_lift]))
  exact Prod.ext this (by simpa [lift, this] using e)

end Reach

def step (t : Fin 2 → ℤ) : torsion k m →+ offsets k m :=
  .mk' (fun s => ⟨fun j => t j • s.1, fun _ _ => zsmul_mem s.2 _⟩) fun _ _ => Subtype.ext (funext fun _ => smul_add ..)

theorem pull_cover (d : ℤ) (u : M k) (ξ : LineBundle (M k)) :
    pull (fun s : M k => d • s + u) (by fun_prop) (cover n ξ) = cover n (pull (fun s : M k => d • s + (n : ℕ) • u) (by fun_prop) ξ) := by
  simp only [cover, pull_pull, smul_add, smul_comm d]

variable [CharZero k] [Uncountable k]

namespace Reach
variable (h : Reach m n z)

omit [Finite F] [Uncountable k] in
theorem exists_lines (one : ∃ j, t j = 1) : ∃ (R : Type) (_ : Fintype R) (ρ : R → offsets k m), (Fintype.card R : ℝ) = Nat.card (offsets k m) / n ^ 2 ∧
    (∀ ω : offsets k m, ∃ (r : R) (l : torsion k n), along (ρ r) t l = ω.1) ∧ ∀ {G : Type} (f : G → F), ∃ e : R × G × torsion k n ≃ G × offsets k m,
      (∀ r p, (e (r, p)).1 = p.1) ∧ ∀ r p, (e (r, p)).2.1 = along (ρ r) t (h.lift (f p.1, p.2)) := by
  obtain ⟨j, one⟩ := one
  obtain ⟨R, i, ρ, c, s, e⟩ := exists_orbits ((step t).comp (AddSubgroup.inclusion h.le)) fun a b e =>
    Subtype.ext (by simpa only [one, one_smul] using show t j • a.1 = t j • b.1 from congrArg (·.1 j) e)
  refine ⟨R, i, ρ, by simp [← c, card_torsion], fun ω => (s ω).imp fun _ => .imp fun _ => congrArg Subtype.val, fun f => ?_⟩
  exact (e fun b => step t (h.base (f b))).imp fun e q => ⟨fun r p => by rw [q], fun r p => by rw [q, AddMonoidHom.comp_apply, ← map_add]; rfl⟩

end Reach

namespace Fibres
variable {W : Fibres k L ι}

omit [Uncountable k] in
theorem Pushed.exc_le_card_offsets_mul {N : L.Sub ((F × offsets k m) × ι)} (v : W.Pushed t n ξ z N) (one : ∃ j, t j = 1) (h : Reach m n z)
    (few : ∀ (ω : offsets k m) N, W.Valued ω t (cover n ξ) (h.lift · = ·) N → exc N (W.bot fun a => along ω t (h.lift a)) ≤ K) :
    exc N (W.bot (·.2)) ≤ Nat.card (offsets k m) / n ^ 2 * K := by
  obtain ⟨R, _, ρ, c, -, e⟩ := h.exists_lines one
  obtain ⟨e, fst, snd⟩ := e id
  refine (excess_mono₃ (le_glue e N) (W.bot_eq_glue (e := e) (p := fun p => p.2.1) snd).ge).trans ?_
  rw [excess_glue₂, ← c, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun r _ => ?_
  exact few _ _ ((v (ρ r)).part (fun p => e (r, p)) (by rintro p _ rfl; simp [fst, snd]))

omit [Uncountable k] in
theorem HasSectionUpperBound.pushed (few : W.HasSectionUpperBound t r g δ) (one : ∃ j, t j = 1) (h : Reach m n z) (i : Injective z) {N : L.Sub ((F × offsets k m) × ι)}
    (v : W.Pushed t n ξ z N) : exc N (W.bot (·.2)) ≤ Nat.card (offsets k m) / n ^ 2 * (r * max (n ^ 2 * ξ.deg + g) 0 + δ) :=
  v.exc_le_card_offsets_mul one h fun ω _ v => by simpa using few (offset_mem ω) (h.injective i) v

theorem pushed_glue (h : Reach m n z) {R : Type} [Finite R] {ρ : R → offsets k m} {e : R × F × torsion k n ≃ F × offsets k m} {N : R → L.Sub (_ × ι)}
    (onto : ∀ ω : offsets k m, ∃ (r : R) (l : torsion k n), along (ρ r) t l = ω.1) (fst : ∀ r p, (e (r, p)).1 = p.1)
    (snd : ∀ r p, (e (r, p)).2.1 = along (ρ r) t (h.lift p)) (v : ∀ r, W.Valued (ρ r) t (cover n ξ) (h.lift · = ·) (N r)) : W.Pushed t n ξ z (glue e N) := fun ω => by
  obtain ⟨r, l, q⟩ := onto ω
  have := (v r).slide (torsion_le n l.2)
  rw [q, show pull (· + l.1) _ (cover n ξ) = cover n ξ by simpa [mem_torsion.1 l.2] using pull_cover (n := n) 1 l ξ] at this
  refine this.select fun x mem => ⟨_, (mem_glue e).1 mem r, fun b s a => ?_⟩
  obtain ⟨l', eq⟩ := h.exists_eq (a := b.1) (s := s + l) (by simp [a.1, mem_torsion.1 l.2])
  exact ⟨_, eq, fun i => congrArg (x ⟨·, i⟩) (Prod.ext (fst r (b.1, l')).symm (Subtype.ext (by simp [snd, eq, a.2, ← q])))⟩

theorem Many.pushed {D : Adding L} (many : W.Many t r δ D K) (one : ∃ j, t j = 1) (h : Reach m n z) (i : Injective z) (pos : 0 < ξ.deg)
    (le : ξ.deg ≤ Nat.card F) (lo : ∀ ω : offsets k m, D.Fin (W.lo ω)) : ∃ N, W.Has D.Fin (fun p : F × offsets k m => p.2) N ∧ W.Pushed t n ξ z N ∧
      D.deg (W.bot fun p : F × offsets k m => p.2) - D.deg N ≤ Nat.card (offsets k m) / n ^ 2 * K ∧ ∀ {G : Type} [Finite G] {f : G → F}, Injective f →
        Nat.card G ≤ ξ.deg → Nat.card (offsets k m) / n ^ 2 * (r * (Nat.card G * n ^ 2) - δ) ≤ exc (part (Prod.map f id) N) (W.bot (·.2)) := by
  obtain ⟨R, _, ρ, c, onto, E⟩ := h.exists_lines one
  obtain ⟨e, fst, snd⟩ := E id
  choose N has v deg large using fun r => many (ξ := cover n ξ) (offset_mem (ρ r)) (h.injective i) (h.le_deg pos) (by simpa [card_torsion, mul_comm (Nat.card F : ℤ)])
  refine ⟨glue e N, has_glue snd has, pushed_glue h onto fst snd v, ?_, fun {G} _ f i l => ?_⟩
  · rw [W.bot_eq_glue (e := e) (p := fun p => p.2.1) snd, D.deg_glue e fun r => (has r).mem, D.deg_glue e fun r => D.Fin.pi fun p => by simpa only [snd] using lo (e (r, p)).2,
      ← Finset.sum_sub_distrib, ← c, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun r _ => deg r
  · obtain ⟨e', fst', snd'⟩ := E f
    refine le_trans ?_ (excess_mono₃ (glue_le_part e e' (g := Prod.map f id) fun r a => Prod.ext (by simp [fst, fst']) (Subtype.ext (by simp [snd, snd'])))
      (W.bot_eq_glue (e := e') (p := fun p => p.2.1) snd').le)
    rw [excess_glue₂, ← c, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun r _ => ?_
    simpa [card_torsion, Prod.map] using large r (i.prodMap injective_id) (by simpa [card_torsion, mul_comm (Nat.card G : ℤ)])

theorem Surface.pushed {P : Class L} (surface : W.Surface ![1, -1] ![0, 1] r δ w P) (h : Reach m n z) (i : Injective z) (pos : 0 < ξ.deg) (pos' : 0 < η.deg)
    (le : ξ.deg + η.deg ≤ Nat.card F) : ∃ N, W.Has P (fun p : (F × F) × offsets k m => p.2) N ∧
      Nat.card (offsets k m) / n ^ 4 * (r * (n ^ 2 * ξ.deg * (n ^ 2 * η.deg)) - δ * (n ^ 2 * ξ.deg + n ^ 2 * η.deg + w)) ≤ exc N (W.bot (·.2)) ∧
      (∀ b, W.Pushed ![1, -1] n ξ z (part (Prod.map (·, b) id) N)) ∧ (∀ a, W.Pushed ![0, 1] n η z (part (Prod.map (a, ·) id) N)) ∧
      W.Pushed ![1, 0] n (ξ * η) z (part (Prod.map (fun a => (a, a)) id) N) := by
  let j := (step (k := k) (m := m) ![1, -1]).coprod (step ![0, 1])
  have val (ω : offsets k m) s : (ω + j s).1 = along (along ω ![1, -1] s.1) ![0, 1] s.2 := (add_assoc ω.1 (step _ s.1).1 (step _ s.2).1).symm
  have inj : Injective j := (injective_iff_map_eq_zero j).2 fun s e => by
    have a := congrFun (val 0 s) 0
    have b := congrFun (val 0 s) 1
    simp [e, along] at a b
    exact Prod.ext (Subtype.ext a.symm) (Subtype.ext (by simpa [← a] using b.symm))
  let incl := AddSubgroup.inclusion h.le
  obtain ⟨R, _, ρ, c, onto, E⟩ := exists_orbits (j.comp (incl.prodMap incl))
    (inj.comp ((AddSubgroup.inclusion_injective h.le).prodMap (AddSubgroup.inclusion_injective h.le)))
  obtain ⟨e₀, spec⟩ := E fun p : F × F => j (h.base p.1, h.base p.2)
  let e := ((Equiv.refl R).prodCongr (.prodProdProdComm F (torsion k n) F (torsion k n))).trans e₀
  have fst r p : (e (r, p)).1 = (p.1.1, p.2.1) := congrArg Prod.fst (spec ..)
  have snd r p : (e (r, p)).2.1 = along (along (ρ r) ![1, -1] (h.lift p.1)) ![0, 1] (h.lift p.2) := by
    rw [show e (r, p) = _ from spec .., AddMonoidHom.comp_apply, ← map_add]; exact val ..
  choose N has large v using fun r => surface (ξ := cover n ξ) (η := cover n η) (offset_mem (ρ r)) (h.injective i) (h.le_deg pos) (h.le_deg pos')
    (by simpa [card_torsion, ← mul_add, mul_comm (Nat.card F : ℤ)])
  have line d (hd : d ∈ ({(1, 0), (0, 1), (1, 1)} : Set (ℤ × ℤ))) (f : F → F × F) (u : torsion k m × torsion k m)
      (eq : ∀ a, z (f a).1 = d.1 • (z a).1 + (n : ℕ) • u.1.1 ∧ z (f a).2 = d.2 • (z a).1 + (n : ℕ) • u.2.1) :
      W.Pushed (d.1 • ![1, -1] + d.2 • ![0, 1]) n (pull (fun s : M k => d.1 • s + (n : ℕ) • u.1.1) (by fun_prop) ξ *
        pull (fun s : M k => d.2 • s + (n : ℕ) • u.2.1) (by fun_prop) η) z (part (Prod.map f id) (glue e N)) := fun ω => by
    obtain ⟨r, l, q⟩ := onto (ω - j u)
    rw [eq_sub_iff_add_eq, AddMonoidHom.comp_apply, add_assoc, ← map_add] at q
    replace q : along (along (ρ r) ![1, -1] (l.1.1 + u.1.1)) ![0, 1] (l.2.1 + u.2.1) = ω.1 := (val _ (incl.prodMap incl l + u)).symm.trans (congrArg Subtype.val q)
    have := v r d hd ⟨l.1 + u.1, add_mem (torsion_le n l.1.2) (torsion_le m u.1.2)⟩ ⟨l.2 + u.2, add_mem (torsion_le n l.2.2) (torsion_le m u.2.2)⟩
    simp only [q, pull_cover, smul_add, mem_torsion.1 l.1.2, mem_torsion.1 l.2.2, zero_add, ← map_mul] at this
    refine this.select fun _ mem => ?_
    obtain ⟨x, mem', rfl⟩ := mem_part.1 mem
    refine ⟨_, (mem_glue e).1 mem' r, fun b s a => ?_⟩
    obtain ⟨l₁, e₁⟩ := h.exists_eq (a := (f b.1).1) (s := d.1 • s + (l.1 + u.1)) (by simp [smul_comm (n : ℕ) d.1, a.1, mem_torsion.1 l.1.2, eq])
    obtain ⟨l₂, e₂⟩ := h.exists_eq (a := (f b.1).2) (s := d.2 • s + (l.2 + u.2)) (by simp [smul_comm (n : ℕ) d.2, a.1, mem_torsion.1 l.2.2, eq])
    refine ⟨(_, _), ⟨e₁, e₂⟩, fun i => congrArg (x ⟨·, i⟩) (Prod.ext (by rw [fst]; rfl) (Subtype.ext ?_))⟩
    rw [snd, e₁, e₂]
    refine a.2.trans (q ▸ funext fun i => ?_)
    simp only [along, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; module
  have const (u : M k) (ξ) : pull (fun _ : M k => u) (.const u) ξ = 1 := by
    obtain ⟨g, a, n⟩ := exists_at ξ u
    exact ext_at fun p => ⟨fun _ => g u, n u, IsSectionNear.pull (.const u) a, const_mem _ p⟩
  refine ⟨glue e N, has_glue snd has, ?_, fun b => ?_, fun a => ?_, ?_⟩
  · rw [W.bot_eq_glue (e := e) (p := fun p => p.2.1) snd, excess_glue₂, show (Nat.card (offsets k m) / n ^ 4 : ℝ) = Fintype.card R by simp [← c, card_torsion, ← pow_add], ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun r _ => by simpa using large r
  · simpa [const] using line (1, 0) (by simp) (·, b) (0, h.base b) (by simp)
  · simpa [const] using line (0, 1) (by simp) (a, ·) (h.base a, 0) (by simp)
  · simpa using line (1, 1) (by simp) (fun a => (a, a)) 0 (by simp)

end Fibres
end GaussianFoundations.Points.Construction.Transport
