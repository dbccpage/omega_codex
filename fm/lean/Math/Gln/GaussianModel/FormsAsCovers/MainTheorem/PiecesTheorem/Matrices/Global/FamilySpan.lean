import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.MatchingSubspaces

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix NearSectionPair
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_eq_zero_of_le relLength_map_left relLength_mono₂ relLength_of_le₂ relLength_sup_le₂ relLength_triangle₂ relLength_map_le₂)
open Free (act act_act)

local notation "I" => ℕ × ℕ × ℕ

theorem tendsto_square : Tendsto (fun n : ℕ => ((n : ℝ), (n : ℝ))) atTop atTop := tendsto_atTop_diagonal.comp tendsto_natCast_atTop_atTop

section
variable {K M N ι : Type} [OpField K] [AddCommGroup M] [Module Kᵐᵒᵖ M] [Module.Finite Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N] [Module.Finite Kᵐᵒᵖ N]

theorem excess_top_le_card_mul_of_range [Fintype ι] {f : ι → M →ₗ[Kᵐᵒᵖ] N} (onto : ⨆ i, (f i).range = ⊤) {A B} (h : ∀ i, Submodule.map (f i) A ≤ B) : xs ⊤ B ≤ Fintype.card ι * xs ⊤ A := by
  classical
  rw [← onto, ← Finset.sup_univ_eq_iSup, ← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [relLength_eq_zero_of_le]
  | insert i s n k => grw [Finset.sup_insert, relLength_sup_le₂, k, Finset.card_insert_of_notMem n, ← Submodule.map_top, relLength_mono₂ le_rfl (h i), relLength_map_le₂]; push_cast; linarith

section
variable {α : Type} [Fintype α] {M N : α → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module Kᵐᵒᵖ (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module Kᵐᵒᵖ (N i)]

theorem iSup_piMap {f : ι → ∀ r, M r →ₗ[Kᵐᵒᵖ] N r} (h : ∀ r, ⨆ j, (f j r).range = ⊤) : ⨆ j, (LinearMap.piMap (f j)).range = ⊤ := by
  classical
  refine top_unique ((LinearMap.iSup_range_single ..).ge.trans (iSup_le fun r => ?_))
  rw [← Submodule.map_top, ← h, Submodule.map_iSup]
  refine iSup_mono fun j => ?_
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨Pi.single r x, funext (Pi.apply_single (f j ·) (fun _ => map_zero _) r x)⟩

theorem mass_ker [∀ i, Module.Finite Kᵐᵒᵖ (M i)] (f : ∀ r, M r →ₗ[Kᵐᵒᵖ] N r) : mass (LinearMap.piMap f).ker = ∑ r, mass (f r).ker := by
  rw [mass, show (LinearMap.piMap f).ker = .pi .univ (f · |>.ker) by ext; simp [funext_iff], ← Submodule.pi_univ_bot, Rk.pi]
  exact ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top ⊥) (Rk.mono_left le_top)

end

omit [Module.Finite Kᵐᵒᵖ M]

theorem saturated_closure (A : Submodule Kᵐᵒᵖ M) : Saturated (Rk.closure A) := Rk.closed_closure A

theorem closure_le {A B : Submodule Kᵐᵒᵖ M} (s : Saturated B) (l : A ≤ B) : Rk.closure A ≤ B := (Rk.closure_mono l).trans (s (Rk.closure_self B))

theorem mass_closure (A : Submodule Kᵐᵒᵖ M) : mass (Rk.closure A) = mass A := congrArg ENNReal.toReal (Rk.closure_left ..)

end

variable {F Ω P ι κ : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι] [Fintype κ]
  {S : Exchange Y.C F} (T : NearSectionPair H S) (L : Flat fun _ => M) {a b c o : Deg H} {u v w : ℝ × ℝ} {s t : I → Y.Ring} {z : Y.flat.Fn}

structure NearSectionPair.Room where
  U : Set Site
  le : T.reserved ⊆ U
  site : Site ↪ Site
  off : Set.range site ⊆ Uᶜ

variable {T} (R : T.Room)

namespace NearSectionPair.Room

structure Fresh (a b : Deg H) (s : I → Y.Ring) : Prop where
  sec (q) : s q ∈ Y.all.sec ↑(b - a)
  lies : Lies R.Uᶜ s
  wide : Y.seq s ∈ Y.wideSec ↑(b - a)

variable {R}

theorem Fresh.free (h : R.Fresh a b s) : T.IsFree a b s := ⟨h.1, h.2.mono (Set.compl_subset_compl.2 R.le)⟩
theorem Fresh.mul (k : R.Fresh b c t) (h : R.Fresh a b s) : R.Fresh a c (t * s) := ⟨(k.free.mul h.free).1, (lies_prod.2 ⟨k.2, h.2⟩).of (by simp +contextual [smul_mul']),
  Y.seq.map_mul t s ▸ Y.wide.mul_mem_sub h.wide k.wide⟩
theorem Fresh.mono (h : R.Fresh a b s) (p : 0 ≤ u) (e : o - c = b - a + T.deg u) : R.Fresh c o s := ⟨fun q => Y.sec_le (e ▸ le_add_of_nonneg_right (T.nonneg p)) (h.1 q), h.2,
  wideSec_mono (e ▸ le_add_of_nonneg_right (T.nonneg p)) h.wide⟩
theorem Fresh.of (h : R.Fresh a b s) (e : o - c = b - a := by (try simp only [map_add]); abel) : R.Fresh c o s := ⟨e ▸ h.1, h.2, e ▸ h.3⟩
theorem Fresh.mem (h : R.Fresh a b s) (e : o - c = b - a := by (try simp only [map_add]); abel) : Y.seq s ∈ Y.wideSec ↑(o - c) := e ▸ h.wide
theorem Fresh.add (h : R.Fresh a b s) (g) : R.Fresh (a + g) (b + g) s := h.of
theorem Fresh.comp (k : R.Fresh b c t) (h : R.Fresh a b s) (x) : act L b c (Y.seq t) (act L a b (Y.seq s) x) = act L a c (Y.seq (t * s)) x := by
  rw [act_act L h.wide k.wide, RingHom.map_mul]
theorem Fresh.lim (h : R.Fresh a b s) (v x) : (h.free.maps M).lim L v x = act L _ _ (Y.seq s) x := Maps.lim_ofSeq L h.1 h.free.2 h.wide x

theorem Fresh.comm (h : R.Fresh a b s) (m : z ∈ Y.wideSec ↑(c - a)) (on : Lies R.U z) (e : o - c = b - a) (x) :
    act L b o z (act L a b (Y.seq s) x) = act L c o (Y.seq s) (act L a c z x) := by
  rw [act_act L h.wide ((sub_eq_sub_iff_sub_eq_sub.1 e) ▸ m), act_act L m (h.of e).wide, (Apart.commute ⟨_, on, h.2.of fun g e => by rw [← seq_smul, e]⟩).eq]

variable (R) {L} (𝒵 : T.Family L fun _ : Unit => o)

abbrev Leads (b : Deg H) := {p : (ℝ × ℝ) × (I → Y.Ring) // 0 ≤ p.1 ∧ R.Fresh (o + T.deg (p.1 + 1)) b p.2}

def span (b : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b) := Rk.closure (⨆ p : R.Leads (o := o) b, (𝒵 p.1.1).map (act L _ b (Y.seq p.1.2) ∘ₗ .proj ()))

structure Keeps (u : ℝ × ℝ) (z : Y.flat.Fn) : Prop where
  nonneg : 0 ≤ u
  mem : z ∈ Y.wideSec (T.deg u)
  lies : Lies R.U z
  out {v : ℝ × ℝ} : 0 ≤ v → ∀ x ∈ 𝒵 v, (fun i => act L _ _ z (x i)) ∈ 𝒵 (v + u)

variable {R 𝒵}

theorem mem_span (p : 0 ≤ v) (h : R.Fresh (o + T.deg (v + 1)) b s) {x} (m : x ∈ 𝒵 v) : act L _ b (Y.seq s) (x ()) ∈ R.span 𝒵 b :=
  Rk.le_closure _ (Submodule.mem_iSup_of_mem ⟨(v, s), p, h⟩ ⟨x, m, rfl⟩)

theorem span_le {N} (sat : Saturated N) (h : ∀ v ≥ 0, ∀ s, R.Fresh (o + T.deg (v + 1)) b s → ∀ x ∈ 𝒵 v, act L _ b (Y.seq s) (x ()) ∈ N) : R.span 𝒵 b ≤ N :=
  closure_le sat (iSup_le fun p => Submodule.map_le_iff_le_comap.2 (h _ p.2.1 _ p.2.2))

theorem Fresh.keeps (h : R.Fresh a b s) : R.span 𝒵 a ≤ (R.span 𝒵 b).comap (act L a b (Y.seq s)) := span_le ((saturated_closure _).comap _) fun _ p _ k _ m =>
  Set.mem_of_eq_of_mem (s := R.span 𝒵 b) (h.comp L k _) (mem_span p (h.mul k) m)

theorem Keeps.wide (h : R.Keeps 𝒵 u z) (e : b - a = T.deg u := by (try simp only [map_add]); abel) : z ∈ Y.wideSec ↑(b - a) := e ▸ h.mem

theorem Keeps.keeps (h : R.Keeps 𝒵 u z) (e : b - a = T.deg u) : R.span 𝒵 a ≤ (R.span 𝒵 b).comap (act L a b z) := span_le ((saturated_closure _).comap _) fun v p s k x m => by
  have eq : b - (o + T.deg (v + u + 1)) = a - (o + T.deg (v + 1)) := by rw [eq_add_of_sub_eq e]; simp only [map_add]; abel
  rw [Submodule.mem_comap, k.comm L (c := o + T.deg (v + u + 1)) h.wide h.lies eq]
  have := mem_span (add_nonneg p h.nonneg) (k.of eq) (h.out p _ m)
  exact this

variable (R 𝒵) in
def Doubles (c : κ → Deg H) : Prop := ∀ n : ℕ, 0 < n → ∃ z : Fin 2 × Fin 2 → Y.flat.Fn, (∀ j, R.Keeps 𝒵 (n, n) (z j)) ∧
  ∀ r, ⨆ j, (act L (c r + T.deg (n, n)) (c r + T.deg (n, n) + T.deg (n, n)) (z j)).range = ⊤

variable (T L) in
def _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Faithful (c : Deg H) : Prop := ∀ ⦃u⦄ ⦃s : I → Y.Ring⦄, 0 ≤ u → (∀ q, s q ∈ Y.all.sec (T.deg u)) → IsUnit (Y.seq s) ∧ Y.seq s ∈ Y.wideSec 0 →
  Tendsto (fun n : ℕ => mass (act L (c + T.deg (n, n)) (c + T.deg (n, n) + T.deg u) (Y.seq s)).ker / n ^ 2) atTop (𝓝 0)

variable {φ : F →ₒ Ω} {W : Plane S φ T.reserved} {𝒪 : Order Y.C F} {k : ℕ} {l : κ → ℕ} {b : ι → Deg H} {c : κ → Deg H} {f : κ → ι → I → Y.Ring} [Serves Y.C F]
  (A : T.Frame L 𝒪 o k) (B : ∀ r, T.Frame L 𝒪 (c r) (l r)) (Z : Submodule (Up W.E)ᵐᵒᵖ ((Σ _ : Unit, Fin k) → Up W.E)) (fresh : ∀ r j, R.Fresh (b j) (c r) (f r j))

def hull := ⨆ p : {p : ι × _ // R.Fresh o (b p.1) p.2}, Z.map (Mx.lin (W.lift <| pushMat (fun _ => A) B fun r _ => ((fresh r _).mul p.2).free.maps M))

variable (𝒵) in
def image (v : ℝ × ℝ) := (Submodule.pi .univ fun j => R.span 𝒵 (b j + T.deg v)).map (push L (fun r j => (fresh r j).free.maps M) v)

variable {A Z} (h : W.Matches (fun _ => A) 𝒵 Z) (clears : T.Clears)
include h

theorem matches_iSup {α : Type} (g : α → ∀ r, Unit → T.Maps M o (c r)) (E : Finset α) :
    W.Matches B (fun v => ⨆ t : E, (𝒵 v).map (push L (g t) _)) (⨆ t : E, Z.map (Mx.lin (W.lift <| pushMat (fun _ => A) B (g t)))) := by
  classical
  simp only [iSup_subtype]
  induction E using Finset.induction with
  | empty => simpa using .bot
  | insert t E _ k => simpa only [Finset.iSup_insert] using (h.map B (g t)).sup k

omit h [Serves Y.C F] in
theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.tendsto_diag {f : ℝ × ℝ → ℝ} {r} (t : Tendsto (fun v => f v / area v) atTop (𝓝 r)) (u : ℝ × ℝ) :
    Tendsto (fun n : ℕ => f (((n : ℝ), (n : ℝ)) - u) / n ^ 2) atTop (𝓝 r) := by
  have a := tendsto_square
  have b := tendsto_atTop_add_const_right _ (-u) a
  refine (_root_.mul_one r ▸ (t.comp b).mul ((tendsto_ratio u).comp a)).congr' ((b.eventually_ge_atTop 1).mono fun n l => ?_)
  exact (div_mul_div_cancel₀ (one_pos.trans_le (one_le_area l)).ne').trans (congrArg _ (area_diag n.cast_nonneg))

include clears

theorem le_image {r} (lt : r < mass (hull A B Z fresh)) : ∀ᶠ n : ℕ in atTop, r < mass (image 𝒵 fresh (n, n)) / n ^ 2 := by
  classical
  obtain ⟨E, lt⟩ := exists_finite _ lt
  filter_upwards [(tendsto_diag ((matches_iSup B h (fun (p : {p : ι × _ // R.Fresh o (b p.1) p.2}) r _ => ((fresh r _).mul p.2).free.maps M) E).tendsto clears) 1).eventually_const_lt lt,
    eventually_ge_atTop 1] with n lt one
  obtain ⟨v, z, e⟩ : ∃ v ≥ 0, ((n : ℝ), (n : ℝ)) - 1 = v := ⟨_, sub_nonneg.2 (and_self_iff.2 (Nat.one_le_cast.2 one)), rfl⟩
  rw [e] at lt; rw [eq_add_of_sub_eq e]
  refine lt.trans_le (div_le_div_of_nonneg_right (mass_mono (iSup_le ?_)) (sq_nonneg _))
  rintro ⟨⟨⟨j, s⟩, k⟩, _⟩ _ ⟨x, m, rfl⟩
  refine ⟨Pi.single j _, Submodule.le_comap_single_pi _ (mem_span z (k.add _) m), funext fun r => ?_⟩
  rw [push_apply, push_apply, Fintype.sum_eq_single j fun _ n => by rw [Pi.single_eq_of_ne n, LinearMap.map_zero], Pi.single_eq_same, Fintype.sum_unique, (fresh r j).lim,
    ((fresh r j).mul k).lim]
  exact ((fresh r j).add _).comp L (k.add _) _

variable (one : ∀ {u}, 0 ≤ u → R.Keeps 𝒵 u 1)
include one

set_option maxHeartbeats 800000 in
theorem image_le (double : R.Doubles 𝒵 c) (faithful : ∀ r, T.Faithful L (c r)) {σ}
    (size : Tendsto (fun n : ℕ => mass (⊤ : Submodule Y.flat.Cᵐᵒᵖ (∀ r, L.mod.obj (c r + T.deg (n, n)))) / n ^ 2) atTop (𝓝 σ)) {n : ℕ} (pos : 0 < n)
    (B : ∀ r, T.Frame L 𝒪 (c r + T.deg (n, n)) (l r)) :
    σ - mass (hull (b := (b · + T.deg (n, n))) (f := f) A B Z fun r j => (fresh r j).of) ≤ xs ⊤ (image 𝒵 fresh (n, n)) / n ^ 2 := le_of_forall_pos_le_add fun ε z => by
  classical
  let J (m : ℕ) (p : Σ j, R.Leads (o := o) (b j + T.deg (n, n))) : Submodule Y.flat.Cᵐᵒᵖ (∀ r, L.mod.obj (c r + T.deg (m, m))) :=
    ⨆ (v) (_ : v + ((n : ℝ), (n : ℝ)) = p.2.1.1 + ((m : ℝ), (m : ℝ))), (𝒵 v).map (.pi fun r => act L _ _ (Y.seq (f r p.1 * p.2.1.2)) ∘ₗ .proj ())
  have mem {m p v x} (e) (k : x ∈ 𝒵 v) : _ ∈ J m p := Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem e ⟨x, k, rfl⟩)
  have joins {w v} (p : Σ j, R.Leads (o := o) (b j + T.deg (n, n))) (e : v + ((n : ℝ), (n : ℝ)) = p.2.1.1 + w) (r) : R.Fresh (o + T.deg (v + 1)) (c r + T.deg w) (f r p.1 * p.2.1.2) :=
    ((fresh r p.1).of (c := b p.1 + T.deg w)).mul (p.2.2.2.of (by rw [eq_sub_of_add_eq e]; simp only [map_add, map_sub]; abel))
  have first : image 𝒵 fresh (n, n) ≤ Rk.closure (⨆ p, J n p) := by
    rw [image, ← Submodule.iSup_map_single, Submodule.map_le_iff_le_comap]
    refine iSup_le fun j => Submodule.map_le_iff_le_comap.2 (span_le (((saturated_closure _).comap _).comap _) fun v p s k x m => Rk.le_closure _ <|
      Submodule.mem_iSup_of_mem ⟨j, (v, s), p, k⟩ (Set.mem_of_eq_of_mem (funext fun r => ?_) (mem rfl m)))
    rw [push_apply, Fintype.sum_eq_single j fun _ n => by simp [n], (fresh r j).lim, LinearMap.single_apply, Pi.single_eq_same]
    exact ((fresh r j).add _).comp L k _
  obtain ⟨E, lt⟩ := exists_finite (J n) ((sub_lt_self _ (show 0 < ε * n ^ 2 by positivity)).trans_le ((mass_mono first).trans (mass_closure _).le))
  have nonneg {v u : ℝ × ℝ} {m : ℕ} (l : n ≤ m) (p : 0 ≤ u) (e : v + ((n : ℝ), (n : ℝ)) = u + ((m : ℝ), (m : ℝ))) : 0 ≤ v :=
    nonneg_of_le_add_left (e ▸ le_add_of_nonneg_of_le p (and_self_iff.2 (Nat.cast_le.2 l)) : ((n : ℝ), (n : ℝ)) ≤ _)
  have step {m : ℕ} (l : n ≤ m) : xs ⊤ (⨆ p : E, J (m + m) p) / (m + m : ℕ) ^ 2 ≤ xs ⊤ (⨆ p : E, J m p) / m ^ 2 := by
    obtain ⟨y, keeps, onto⟩ := double m (pos.trans_le l)
    have two : (((m + m : ℕ) : ℝ), ((m + m : ℕ) : ℝ)) = ((m : ℝ), (m : ℝ)) + ((m : ℝ), (m : ℝ)) := by simp
    grw [excess_top_le_card_mul_of_range (f := fun j => .piMap fun r => act L (c r + T.deg (m, m)) (c r + T.deg ((m + m : ℕ), (m + m : ℕ))) (y j)) (A := ⨆ p : E, J m p) ?_ fun j => ?_]
    · exact le_of_eq (by simp; ring)
    · exact iSup_piMap fun r => by rw [two, map_add, ← add_assoc]; exact onto r
    simp only [Submodule.map_le_iff_le_comap]
    refine iSup_le fun p => iSup₂_le fun v e => Submodule.map_le_iff_le_comap.2 fun x k => Submodule.mem_iSup_of_mem p (Set.mem_of_eq_of_mem (funext fun r => ?_)
      (mem (m := m + m) (p := p.1) (by rw [add_right_comm, e, two, add_assoc]) ((keeps j).out (nonneg l p.1.2.2.1 e) x k)))
    exact (joins p e r).comm L (keeps j).wide (keeps j).lies (by simp only [two, map_add]; abel) _
  have all (i : ℕ) : xs ⊤ (⨆ p : E, J (n * 2 ^ i) p) / (n * 2 ^ i : ℕ) ^ 2 ≤ xs ⊤ (⨆ p : E, J n p) / n ^ 2 := by
    induction i with
    | zero => rw [pow_zero, Nat.mul_one]
    | succ i k => rw [pow_succ 2, ← mul_assoc, mul_two]; exact (step (Nat.le_mul_of_pos_right _ (by positivity))).trans k
  obtain ⟨C, big⟩ := (eventually_all.2 fun p : E => tendsto_square.eventually_ge_atTop p.1.2.1.1).exists
  let π (p : Σ j, R.Leads (o := o) (b j + T.deg (n, n))) : {p : ι × _ // R.Fresh o (b p.1 + T.deg (n, n)) p.2} := ⟨(p.1, p.2.1.2), p.2.2.2.mono (add_nonneg p.2.2.1 zero_le_one) (by abel)⟩
  have high (p r) : R.Fresh o (c r + T.deg (n, n)) (f r (π p).1.1 * (π p).1.2) := ((fresh r _).add _).mul (π p).2
  have far : 0 ≤ ((n : ℝ), (n : ℝ)) + ((C : ℝ), (C : ℝ)) + 1 := by constructor <;> dsimp <;> positivity
  have t := ((size.sub (tendsto_diag ((matches_iSup B h (fun p r _ => (high p r).free.maps M) E).tendsto clears) (-((C : ℝ), (C : ℝ))))).sub
    (tendsto_finsetSum .univ fun r _ => faithful r (s := 1) far (fun _ => Y.all.one (T.nonneg far)) ⟨isUnit_one.map _, Y.seq.map_one ▸ Y.wide.one le_rfl⟩)).comp (tendsto_atTop_mono (fun i => (Nat.lt_two_pow_self (n := i)).le.trans (Nat.le_mul_of_pos_left _ pos)) tendsto_id)
  rw [Finset.sum_const_zero, sub_zero] at t
  refine (sub_le_sub_left (mass_mono (iSup_le fun p : E => le_iSup_of_le (π p) le_rfl)) σ).trans ((le_of_tendsto' t fun i => le_trans ?_ (all i)).trans ?_)
  swap; · rw [relLength_eq_mass_sup_sub, relLength_eq_mass_sup_sub, top_sup_eq, top_sup_eq, div_add' _ _ _ (by positivity)]; gcongr; linarith
  have l := Nat.le_mul_of_pos_right n (Nat.two_pow_pos i)
  rw [Function.comp_apply]; generalize n * 2 ^ i = m at l
  rw [← Finset.sum_div, ← sub_div, ← sub_div, relLength_eq_mass_sup_sub, top_sup_eq, sub_sub]
  gcongr
  let g := LinearMap.piMap fun r => act L (c r + T.deg (m, m)) (c r + T.deg (n, n) + T.deg (((m : ℝ), (m : ℝ)) - -((C : ℝ), (C : ℝ)) + 1)) 1
  refine (mass_map g _).ge.trans (add_le_add (mass_mono (Submodule.map_le_iff_le_comap.2 ?_)) ((mass_mono inf_le_right).trans (le_of_eq ?_)))
  · refine iSup_le fun p => iSup₂_le fun v e => Submodule.map_le_iff_le_comap.2 fun x k => Submodule.mem_iSup_of_mem p ?_
    obtain ⟨u, z, eq⟩ := exists_nonneg_add_of_le (show v ≤ ((m : ℝ), (m : ℝ)) - -((C : ℝ), (C : ℝ)) by
      rw [sub_neg_eq_add, add_comm]; exact (le_add_of_nonneg_right (and_self_iff.2 n.cast_nonneg)).trans (e.trans_le (add_le_add (big p) le_rfl)))
    refine ⟨fun i => act L _ _ 1 (x i), eq ▸ (one z).out (nonneg l p.1.2.2.1 e) x k, funext fun r => ?_⟩
    rw [push_apply, Fintype.sum_unique, (high p r).lim, act_act L (by rw [← eq]; exact (one z).wide) ((high p r).add _).wide, _root_.mul_one]
    refine .symm ((act_act L (joins p e r).wide ((one far).wide ?_) _).trans (by rw [one_mul]; rfl))
    simp only [map_add, sub_neg_eq_add]; abel
  rw [mass_ker, RingHom.map_one]
  refine Finset.sum_congr rfl fun r _ => congrArg (fun b => mass (act L _ b 1).ker) ?_
  simp only [map_add, sub_neg_eq_add]; abel

theorem tendsto_image (double : R.Doubles 𝒵 c) (faithful : ∀ r, T.Faithful L (c r)) (gen : ∀ r, T.Generates L (c r)) (stable : ∀ n : ℕ,
    ∃ (l : κ → ℕ) (C : ∀ r, T.Frame L 𝒪 (c r + T.deg (n, n)) (l r)), mass (hull (b := (b · + T.deg (n, n))) (f := f) A C Z fun r j => (fresh r j).of) ≤ mass (hull A B Z fresh)) :
    Tendsto (fun n : ℕ => mass (image 𝒵 fresh (n, n)) / n ^ 2) atTop (𝓝 (mass (hull A B Z fresh))) := by
  have size := tendsto_finsetSum .univ fun r _ => (gen r).tendsto_dim (B r)
  simp only [← Finset.sum_div, ← Rk_rows L] at size
  refine tendsto_order.2 ⟨fun _ => le_image B fresh h clears, fun r lt => ?_⟩
  filter_upwards [size.eventually_lt_const (lt_add_of_pos_right _ (sub_pos.2 lt)), eventually_gt_atTop 0] with n lt pos
  obtain ⟨_, C, le⟩ := stable n
  have k := image_le fresh h clears one double faithful size pos C
  rw [relLength_eq_mass_sup_sub, top_sup_eq, sub_div] at k; change mass _ / _ < _ at lt; linarith

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Room
