import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.LineAxioms
import Gln.GaussianModel.RationalPoints.Elliptic.Point
import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.GaussianMultiplication

noncomputable section
namespace GaussianFoundations.Points.Fields
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] {m n : ℕ} {f g : M k → k}

def s : M k → k := (pen · 0)
def t : M k → k := (pen · 1)
def y : M k → k := (coord · 3)

def Sec (n : ℕ) (f : M k → k) : Prop := IsForm (X := M k) (.single () n) f

theorem Sec.cast (h : Sec m f) (e : m = n := by omega) : Sec n f := e ▸ h
theorem Sec.mul (h : Sec m f) (h' : Sec n g) : Sec (m + n) (f * g) := by rw [Sec, Finsupp.single_add]; exact IsForm.mul h h'
theorem sec_one : Sec 0 (1 : M k → k) := by rw [Sec, Finsupp.single_zero]; exact .const 1
theorem sec_s : Sec 1 (s (k := k)) := IsForm.pen (X := M k) () 0
theorem sec_t : Sec 1 (t (k := k)) := IsForm.pen (X := M k) () 1
theorem sec_y : Sec 2 (y (k := k)) := IsForm.y (X := M k) ()
theorem Sec.pow (h : Sec 1 f) : ∀ n, Sec n (f ^ n)
  | 0 => pow_zero f ▸ sec_one
  | n + 1 => pow_succ f n ▸ (h.pow n).mul h

def mon (a b : ℕ) : M k → k := s ^ a * t ^ b

theorem sec_mon (a b) : Sec (a + b) (mon (k := k) a b) := (sec_s.pow a).mul (sec_t.pow b)

theorem mem_span_iff {ι : Type} {u v : ι → k} (i) (h : u i = 1) : v ∈ k ∙ u ↔ ∀ j, v j = v i * u j := by
  rw [Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨a, rfl⟩; simp [h], fun e => ⟨v i, (funext e).symm⟩⟩

variable [Ground k]

theorem mem_pencil (p : M k) (v) : v ∈ pencil p ↔ v 0 * t p = v 1 * s p := by
  cases p using M.cases
  · rw [pencil, mem_span_iff 1 rfl]; simp [s, t]
  · rw [pencil, mem_span_iff 0 rfl]; simp [s, t, eq_comm]

def chain (d : ℕ) (p : M k) : Submodule k (Fin (d + 1) → k) := k ∙ fun n : Fin (d + 1) => mon (d - n) n p

theorem mem_chain {d} (p : M k) (v) : v ∈ chain d p ↔ ∀ n : Fin d, v n.castSucc * t p = v n.succ * s p := by
  cases p using M.cases
  · rw [chain, mem_span_iff (.last d) (by simp [mon, t]), Fin.forall_fin_succ']
    simp [mon, s, t, zero_pow_eq, Nat.sub_eq_zero_iff_le, fun n : Fin d => n.2.not_ge]
  · rw [chain, mem_span_iff 0 (by simp [mon, s])]
    simp only [mon, s, t, M.pencil_mk, Pi.mul_apply, Pi.pow_apply, Matrix.cons_val, one_pow, one_mul, mul_one]
    refine ⟨fun h n => by rw [h n.succ, h n.castSucc]; simp [pow_succ, mul_assoc], fun h n => ?_⟩
    induction n using Fin.induction with
    | zero => simp
    | succ n e => simp [← h, e, pow_succ, mul_assoc]

theorem subbundle_chain (d) : Subbundle (chain (k := k) d) := .span ⟨_, fun n : Fin (d + 1) => (sec_mon (d - n) n).cast (n := d)⟩ fun p e => by
  cases p using M.cases
  · simpa [mon, t] using congrFun e (.last d)
  · simpa [mon, s] using congrFun e 0

variable (P : VPoint (M k) V)

theorem mem_pull {ι κ β : Type} [Finite ι] [Finite κ] [Finite β] {G : M k → Submodule k (ι → k)} {F : M k → Submodule k (κ → k)} (e : β → κ → ι)
    (hG : Subbundle G) (hF : Subbundle F) (h : ∀ p v, v ∈ G p ↔ ∀ b, (fun i => v (e b i)) ∈ F p) {x} :
    x ∈ P G ↔ (∀ i, x i ∈ P.base) ∧ ∀ b, (fun i => x (e b i)) ∈ P F := by
  rw [P.mem_comap ((Mat.pull (Function.uncurry e)).toK k) (.subbundle_familySum fun _ => hF) hG (by simpa), P.apply_dpi fun _ => hF]; simp

theorem lineStep_iff (x : Fin 2 → V) : LineStep (P line) (x 0) (x 1) ↔ x ∈ P pencil := by
  let f : Mat (Fin 4 ⊕ Fin 4) (Fin 2) := .pull ![.inl 0, .inl 1] + .pull ![.inr 1, .inr 2]
  have e {V : Type} [AddCommGroup V] [Module k V] (X : Submodule k (Fin 4 → V)) (x) :
      x ∈ (submoduleDirectSum X X).map (actₗ V (f.toK k)) ↔ LineStep X (x 0) (x 1) := by
    simp only [f, Submodule.mem_map, actₗ_apply, act_toK, Mat.pull_app, Mat.add_app, funext_iff, Fin.forall_fin_two]
    exact ⟨fun ⟨_, h, e⟩ => ⟨_, h.1, _, h.2, e⟩, fun ⟨v, hv, w, hw, e⟩ => ⟨Sum.elim v w, ⟨hv, hw⟩, e⟩⟩
  rw [P.image_eq (f.toK k) (.subbundle_directSum .line .line) .pencil, P.apply_submoduleDirectSum .line .line, e]
  intro p; ext v
  rw [e, mem_pencil]
  cases p using M.cases <;> simp [LineStep, line, Submodule.mem_span_singleton, s, t, eq_comm (a := (0 : k))]
  exact ⟨fun ⟨a, b, h, h'⟩ => by rw [← h, ← h']; ring, fun h => ⟨v 0, 0, by simpa⟩⟩

theorem mem_pull_chain {d} (u : ℕ → V) : (fun n : Fin (d + 1) => u n) ∈ P (chain d) ↔ u 0 ∈ P.base ∧ LineChain (P line) d u := by
  rw [mem_pull P (fun n : Fin d => ![n.castSucc, n.succ]) (subbundle_chain d) .pencil (by simp [mem_chain, mem_pencil])]
  refine ⟨fun h => ⟨h.1 0, fun n l => (lineStep_iff P _).2 (h.2 ⟨n, l⟩)⟩, fun h => ?_⟩
  have m (n : Fin d) := (lineStep_iff P fun i => u (![n.castSucc, n.succ] i)).1 (h.2 n n.2)
  exact ⟨Fin.cases h.1 fun n => P.mem_base (m n) 1, m⟩

theorem exists_seq {d} (x : Fin (d + 1) → V) : ∃ u : ℕ → V, (fun n : Fin (d + 1) => u n) = x := ⟨fun n => x (.ofNat _ n), by simp⟩

theorem onto {d u} (b : u 0 ∈ P.base) (h : LineChain (P line) d u) :
    ∃ a b, LineChain (P line) (d + 1) a ∧ LineChain (P line) (d + 1) b ∧ ∀ n ≤ d, u n = a n + b (n + 1) := by
  have c := subbundle_chain (k := k) (d + 1)
  obtain ⟨x, m, e⟩ := P.onto ((Mat.pull (Sum.inl ·.castSucc) + Mat.pull (Sum.inr ·.succ) : Mat _ (Fin (d + 1))).toK k) (c.subbundle_directSum c) (subbundle_chain d)
    (fun p => by
      have e (a b : k) (n : Fin (d + 1)) : a * mon (d + 1 - n) n p + b * mon (d - n) (n + 1) p = (a * s p + b * t p) * mon (d - n) n p := by
        simp [mon, Nat.succ_sub n.is_le]; ring
      ext v
      simp only [Submodule.mem_map, mem_submoduleDirectSum, chain, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨x, ⟨⟨a, ha⟩, b, hb⟩, rfl⟩
        exact ⟨a * s p + b * t p, by ext n; simp [← funext_iff.1 ha, ← funext_iff.1 hb, e]⟩
      · rintro ⟨c, rfl⟩
        obtain ⟨a, b, rfl⟩ : ∃ a b, a * s p + b * t p = c := by cases p using M.cases; exacts [⟨0, c, by simp [t]⟩, ⟨c, 0, by simp [s]⟩]
        exact ⟨Sum.elim (a • fun n : Fin (d + 2) => mon (d + 1 - n) n p) (b • fun n : Fin (d + 2) => mon (d + 1 - n) n p), ⟨⟨a, rfl⟩, b, rfl⟩, by ext; simp [e]⟩)
    ((mem_pull_chain P u).2 ⟨b, h⟩)
  obtain ⟨a, ha⟩ := exists_seq fun n => x (.inl n)
  obtain ⟨b, hb⟩ := exists_seq fun n => x (.inr n)
  rw [P.apply_submoduleDirectSum c c, mem_submoduleDirectSum, ← ha, ← hb, mem_pull_chain, mem_pull_chain] at m
  exact ⟨a, b, m.1.2, m.2.2, fun n l => by simpa [← funext_iff.1 ha, ← funext_iff.1 hb] using (congrFun e ⟨n, by omega⟩).symm⟩

theorem mem_line₀ (v) : v ∈ line (0 : M k) ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 3 = 0 := by
  rw [line, mem_span_iff 2 rfl]; simp [Fin.forall_fin_succ]

theorem mem_line₁ {x y : k} (h v) : v ∈ line (.mk x y h) ↔ v 1 = v 0 * x ∧ v 2 = v 0 * x ^ 2 ∧ v 3 = v 0 * y := by
  rw [line, mem_span_iff 0 rfl]; simp [Fin.forall_fin_succ]

theorem y_sq : (y : M k → k) ^ 2 = s * t ^ 3 - s ^ 3 * t := by ext p; cases p using M.cases <;> simp [s, t, y, *]

theorem _root_.GaussianFoundations.Points.VPoint.isLine : IsLine (P.base : Set V) (P line) where
  mem := P.mem_base
  onto := onto P
  eq_zero {d u} c a b n l := by
    have := (P.mem_ker ((Mat.pull ![0, .last d]).toK k) (subbundle_chain d) (.const ⊥) fun p v => ⟨by simp +contextual, fun ⟨m, e⟩ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
      cases p using M.cases <;> simp [funext_iff, mon, s, t] at e <;> simp [e]⟩).2
      ⟨(mem_pull_chain P u).2 ⟨by simp [a], c⟩, by simp [funext_iff, a, b]⟩
    rw [P.bot] at this; exact congrFun this ⟨n, by omega⟩
  exists_y {a b c} h h' := by
    obtain ⟨x, m, e⟩ := P.onto ((Mat.pull Fin.castSucc).toK k) .line (subbundle_chain 2) (fun p => by
        rw [line, Submodule.map_span, Set.image_singleton, chain]; congr 2
        ext i; cases p using M.cases <;> fin_cases i <;> simp [mon, s, t])
      ((mem_pull_chain P ([a, b, c].getD · 0)).2 ⟨P.mem_base ((lineStep_iff P ![a, b]).1 h) 0, fun n l => by interval_cases n <;> assumption⟩)
    simp [funext_iff, Fin.forall_fin_succ] at e
    exact ⟨x 3, by rw [SetLike.mem_coe]; convert m; ext i; fin_cases i <;> simp [e]⟩
  unique_y {e} h := by
    simpa using (P.mem_ker ((Mat.pull Fin.castSucc).toK k) .line (.const ⊥) fun p v => by
      cases p using M.cases <;> simp [mem_line₀, mem_line₁, funext_iff, Fin.forall_fin_succ] <;> grind).2 ⟨h, by simp [funext_iff, Fin.forall_fin_succ]⟩
  comm {a b c d e f} h h' := by
    rw [SetLike.mem_coe] at h h'
    let u : Fin 6 → M k → k := ![mon 3 0, mon 2 1, mon 1 2, mon 0 3, y * s, y * t]
    have G : Subbundle fun p => k ∙ (u · p) := .span ⟨.single () 3, fun i => by
        fin_cases i; exacts [sec_mon 3 0, sec_mon 2 1, sec_mon 1 2, sec_mon 0 3, sec_y.mul sec_s, sec_y.mul sec_t]⟩
      fun p => by cases p using M.cases <;> simp [u, funext_iff, Fin.forall_fin_succ, mon, s, t]
    have m := (mem_pull P ![![0, 1, 2, 4], ![1, 2, 3, 5]] G .line (x := ![a, b, c, d, e, f]) fun p v => by
      cases p using M.cases
      · rw [mem_span_iff 3 (by simp [u, mon, t])]; simp [mem_line₀, mem_line₁, u, Fin.forall_fin_succ, mon, s, t, y]; grind
      · rw [mem_span_iff 0 (by simp [u, mon, s])]; simp [mem_line₀, mem_line₁, u, Fin.forall_fin_succ, mon, s, t, y]; grind).2
      ⟨by have := P.mem_base h; have := P.mem_base h'; simp_all [Fin.forall_fin_succ],
        Fin.forall_fin_two.2 ⟨by convert h using 1; ext i; fin_cases i <;> rfl, by convert h' using 1; ext i; fin_cases i <;> rfl⟩⟩
    simpa [← lineStep_iff] using P.maps ((Mat.pull ![4, 5]).toK k) G .pencil (fun p => by
      simp [Submodule.mem_span_singleton, mem_pencil, u]; grind) m
  sq {a b c d d' e f g} h h' h'' := by
    rw [SetLike.mem_coe] at h h' h'' ⊢
    let u : Fin 8 → M k → k := ![mon 4 0, mon 3 1, mon 2 2, mon 1 3, mon 0 4, y * mon 2 0, y * mon 1 1, y * mon 0 2]
    have G : Subbundle fun p => k ∙ (u · p) := .span ⟨.single () 4, fun i => by
        fin_cases i
        exacts [sec_mon 4 0, sec_mon 3 1, sec_mon 2 2, sec_mon 1 3, sec_mon 0 4, sec_y.mul (sec_mon 2 0), sec_y.mul (sec_mon 1 1), sec_y.mul (sec_mon 0 2)]⟩
      fun p => by cases p using M.cases <;> simp [u, funext_iff, Fin.forall_fin_succ, mon, s, t]
    have m := (mem_pull P ![![0, 1, 2, 5], ![1, 2, 3, 6], ![2, 3, 4, 7]] G .line (x := ![a, b, c, d, d', e, f, g]) fun p v => by
      cases p using M.cases
      · rw [mem_span_iff 4 (by simp [u, mon, t])]; simp [mem_line₀, mem_line₁, u, Fin.forall_fin_succ, mon, s, t, y]; grind
      · rw [mem_span_iff 0 (by simp [u, mon, s])]; simp [mem_line₀, mem_line₁, u, Fin.forall_fin_succ, mon, s, t, y]; grind).2
      ⟨by have := P.mem_base h; have := P.mem_base h'; have := P.mem_base h''; simp_all [Fin.forall_fin_succ],
        fun j => by fin_cases j <;> [convert h using 1; convert h' using 1; convert h'' using 1] <;> ext i <;> fin_cases i <;> rfl⟩
    convert P.maps (scalarMatrixOf k (fun x : Fin 8 → _ => ![x 5, x 6, x 7, x 3 - x 1]) (by intro _ _ _ _ _ _ g x i; fin_cases i <;> simp)) G .line (fun p => by
      cases p using M.cases <;> simp [Submodule.mem_span_singleton, mem_line₀, mem_line₁, u, mon, s, t, y]; grind) m
    simp

end GaussianFoundations.Points.Fields
