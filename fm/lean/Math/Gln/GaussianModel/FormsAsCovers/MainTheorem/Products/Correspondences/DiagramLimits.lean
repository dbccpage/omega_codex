import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MatchedPairLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedModule

noncomputable section

namespace FormsAsCovers.Summit.Products.Roofs

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Filter Topology Transport Transport.Seeds
open Tests.Filtration (act_of)
open Grand.Limit (Divisors)
open Rate.Seed (dim dim_mono dim_nonneg dim_map_le dim_le_add ofReal_dim)
open Model.Over (mul mul_mul map_mul_apply)
open Submodule (span)

theorem dim_span_le {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] {S : Set V} {r : ℝ}
    (l : ∀ (γ : Type) [Fintype γ] (v : γ → V), (∀ k, v k ∈ S) → dim (span Kᵐᵒᵖ (.range v)) ⊥ ≤ r) : dim (span Kᵐᵒᵖ S) ⊥ ≤ r := by
  classical
  let U (s : Finset S) := span Kᵐᵒᵖ (.range fun k : s => k.1.1)
  have mono : Monotone U := fun s t l => Submodule.span_mono (Set.range_subset_iff.2 fun k => ⟨⟨_, l k.2⟩, rfl⟩)
  replace l s : dim (U s) ⊥ ≤ r := l s _ (·.1.2)
  refine (dim_mono (X' := ⨆ s, U s) (Submodule.span_le.2 fun v m => Submodule.mem_iSup_of_mem {⟨v, m⟩} (Submodule.subset_span ⟨⟨⟨v, m⟩, by simp⟩, rfl⟩)) le_rfl).trans
    (ENNReal.toReal_le_of_le_ofReal ((dim_nonneg ..).trans (l ∅)) ?_)
  rw [Rk.iSup_left mono.directed_le]
  exact iSup_le fun s => (ofReal_dim ..).ge.trans (ENNReal.ofReal_le_ofReal (l s))

theorem dim_le_of_injective {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [Module.Finite Kᵐᵒᵖ W] {f : V →ₗ[Kᵐᵒᵖ] W}
    (i : Function.Injective f) {U U'} (l : U ≤ Submodule.comap f U') : dim U ⊥ ≤ dim U' ⊥ := by
  rw [← LinearMap.ker_eq_bot.2 i, ← Submodule.comap_bot, ← Rate.Seed.dim_map]; exact dim_mono (Submodule.map_le_iff_le_comap.2 l) le_rfl

open Polynomial Finset in
theorem exists_lagrange {R : ℕ} {T : Bool → Finset ℕ} (dis : Disjoint (T true) (T false)) (sub : ∀ c, T c ⊆ Icc 1 R) (c) : ∃ (z : ℕ → ℤ) (n : ℤ), n ≠ 0 ∧
    ∀ {A : Type} [Ring A] (x : A) c', (Seeds.roots (T c')).aeval x = 0 → ∑ i ∈ range (R + 1), z i • x ^ i = ↑(if c' = c then n else 0) := by
  let w (t : ℕ) := Seeds.roots ((Icc 1 R).erase t)
  have zero (t s : ℕ) : (w t).eval (s : ℤ) = 0 ↔ s ∈ (Icc 1 R).erase t := by simp only [w, eval_prod, prod_eq_zero_iff, eval_sub, eval_X, eval_natCast, sub_eq_zero, Nat.cast_inj, exists_eq_right']
  let p := ∑ t ∈ T c, C (∏ s ∈ (T c).erase t, (w s).eval (s : ℤ)) * w t
  have deg : p.natDegree ≤ R := natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_le _ (w t)).trans <| (natDegree_prod_le ((Icc 1 R).erase t) _).trans <|
    (sum_le_card_nsmul _ _ 1 fun (s : ℕ) _ => natDegree_X_sub_C_le (s : ℤ)).trans (by simpa using card_erase_le (s := Icc 1 R) (a := t))
  refine ⟨p.coeff, ∏ s ∈ T c, (w s).eval (s : ℤ), prod_ne_zero_iff.2 (by simp [zero]), fun x c' root => ?_⟩
  have value (s : ℕ) (m : s ∈ T c') : p.eval (s : ℤ) = if c' = c then ∏ s ∈ T c, (w s).eval (s : ℤ) else 0 := by
    have other t (n : t ≠ s) (y : ℤ) : y * (w t).eval (s : ℤ) = 0 := mul_eq_zero_of_right _ ((zero ..).2 (mem_erase.2 ⟨n.symm, sub _ m⟩))
    simp only [p, eval_finsetSum, eval_mul, eval_C]
    split_ifs with e
    · rw [sum_eq_single_of_mem s (e ▸ m) fun t _ n => other t n _, prod_erase_mul _ _ (e ▸ m)]
    · exact sum_eq_zero fun t k => other t (by rw [Finset.disjoint_left] at dis; cases c <;> cases c' <;> grind) _
  generalize (if c' = c then _ else 0 : ℤ) = n at value ⊢
  obtain ⟨q, e⟩ : Seeds.roots (T c') ∣ p - C n := by
    by_cases z : p - C n = 0
    · rw [z]; exact dvd_zero _
    simpa using (Multiset.prod_X_sub_C_dvd_iff_le_roots z ((T c').1.map Nat.cast)).2
      ((Multiset.le_iff_subset ((T c').2.map Nat.cast_injective)).2 fun _ m => by
        obtain ⟨s, k, rfl⟩ := Multiset.mem_map.1 m; exact (mem_roots z).2 (by simp [value s k]))
  rw [← aeval_eq_sum_range' (Nat.lt_succ_of_le deg), eq_add_of_sub_eq e, map_add, map_mul, root]; simp

variable {P I J ι κ : Type} [Divisors P] {d n₀ R l : ℕ} {X : Summit.Model P d} {Y₀ Y Y' : X.Over} {H : (convex P).Convex} {M₀ : Y₀.Mod H} {M : Y.Mod H} {M' : Y'.Mod H}
  {𝒰 : Ultrafilter I} {𝒱 : Ultrafilter J} (C : Ultra n₀ 𝒱 M₀ M) (L : Ultra n₀ 𝒰 M M') {r η : ℝ}

section
variable {a b b' t : Deg H} {s u : Y.Ring}

def shifted (g : Shifted M t) : Shifted M' t := ⟨fun a b => (L.lim a b fun _ => ModuleCat.ofHom (g.app a b)).hom, by
  rintro a b _ _ rfl rfl x v
  obtain ⟨f, e⟩ := L.twist fun _ => g.toHom
  have := f.comm a b x
  rw [e, e] at this; exact congr($this v)⟩

theorem shifted_mul {a' : Deg H} (g : Shifted M t) (h : a + t = a') (k : b + t = b') (s v) : g.app b b' (mul M a b s v) = mul M a' b' s (g.app a a' v) := by
  rw [mul, g.comm h k, mul, show b' - a' = b - a by rw [← h, ← k]; abel]

theorem move_mul (p : SeparatedConstantPair M R) (m : s ∈ Y.all.sec ↑(b - a)) (n : u ∈ Y.all.sec ↑(b' - b)) (v : Bool → M.obj a) :
    p.move b b' u l (fun c => mul M a b s (v c)) = p.move a b' (u * s) l v := funext fun c => congrArg (((p.Λ c).app b').hom ^ l) (mul_mul m n _)

theorem mul_move (p : SeparatedConstantPair M R) (m : s ∈ Y.all.sec ↑(b - a)) (n : u ∈ Y.all.sec ↑(b' - b)) (v c) : mul M b b' u (p.move a b s l v c) = p.move a b' (u * s) l v c := by
  rw [← move_mul p m n]
  exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute (congrArg ModuleCat.Hom.hom ((p.Λ c).comm b b' (Y.all.of (b' - b) u))) l) _).symm

def limit (V : I → Submodule Y.Cᵐᵒᵖ (Bool → M.obj b)) : Submodule Y'.Cᵐᵒᵖ (Bool → M'.obj b) :=
  span _ {w | ∃ (a : _) (u : I → Bool → (M.obj a ⟶ M.obj b)) (x : _), (∀ᶠ q in 𝒰, ∀ y, (u q · y) ∈ V q) ∧ (fun c => L.lim a b (u · c) x) = w}

variable {L} {V : I → Submodule Y.Cᵐᵒᵖ (Bool → M.obj b)} {W : I → Submodule Y.Cᵐᵒᵖ (Bool → M.obj b')}

theorem mem_limit {v} (m : v ∈ limit L V) (w : I → Bool → (M.obj b ⟶ M.obj b')) (h : ∀ᶠ q in 𝒰, ∀ y ∈ V q, (fun c => w q c (y c)) ∈ W q) :
    (fun c => L.lim b b' (w · c) (v c)) ∈ limit L W := by
  refine (Submodule.span_le (p := (limit L W).comap (.pi fun c => (L.lim b b' (w · c)).hom ∘ₗ .proj c))).2 ?_ m
  rintro _ ⟨a, u, x, k, rfl⟩
  exact Submodule.subset_span ⟨a, fun q c => u q c ≫ w q c, x, (h.and k).mono fun q h y => h.1 _ (h.2 y), by simp only [L.comp]; rfl⟩

variable [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y'.C (M'.obj a)] (L)

theorem dim_limit_le (h : ∀ᶠ q in 𝒰, dim (V q) ⊥ ≤ r) : dim (limit L V) ⊥ ≤ r := dim_span_le fun γ _ v m => by
  classical
  choose a u x into e using m
  refine le_trans ?_ (le_of_tendsto (L.rank (a := a) (b := fun _ => b) fun q c k => u k q c) ((h.and (eventually_all.2 into)).mono fun q h => le_trans (dim_mono ?_ le_rfl) h.1))
  · refine dim_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => LinearMap.mem_range.2 ⟨Pi.single k (x k), .trans (funext fun c => ?_) (e k)⟩)) le_rfl
    rw [LinearMap.pi_apply, LinearMap.sum_apply, Fintype.sum_eq_single k fun j n => by simp [n]]; simp
  · rintro _ ⟨y, rfl⟩
    convert sum_mem (t := .univ) fun k _ => h.2 k (y k); ext; simp

theorem le_dim_limit {c} (h : ∀ᶠ q in 𝒰, r ≤ dim ((V q).map (.proj c)) ⊥) : r ≤ dim ((limit L V).map (.proj c)) ⊥ := le_of_forall_pos_le_add fun ε pos => by
  choose u into near using fun q => exists_columns (V q) pos
  have := tendsto_side L u (fun _ (_ : Unit) _ => 𝟙 _) c
  simp only [lim_id, products, iSup_const, ModuleCat.hom_id, LinearMap.id_comp, id, LinearMap.pi_proj, Submodule.map_id] at this
  refine (ge_of_tendsto (this.add_const ε) (h.mono fun q h => ?_)).trans (add_le_add (dim_mono (Submodule.map_mono ?_) le_rfl) le_rfl)
  · have := dim_le_add ((V q).map (.proj c)) ((columns (u q)).map (.proj c)) ⊥
    grw [sup_bot_eq, dim_map_le (Submodule.le_comap_map _ (columns (u q))), near] at this; linarith
  rintro _ ⟨x, rfl⟩
  convert sum_mem (S := limit L V) (t := .univ) fun i _ => Submodule.subset_span ⟨b, (u · · i), x i,
    .of_forall fun q y => into q ⟨Pi.single i y, by ext; cases i <;> simp⟩, rfl⟩
  ext; simp

variable (R) in
structure Means where
  Λ : Bool → (M ⟶ M)
  T : Bool → Finset ℕ
  disjoint : Disjoint (T true) (T false)
  subset (c) : T c ⊆ .Icc 1 R
  root (c b) : (roots (T c)).aeval ((Λ c).app b).hom = 0
  comm (c a b u) : (Λ c).app a ≫ C.lim a b (fun _ => u) = C.lim a b (fun _ => u) ≫ (Λ c).app b

variable {C}

abbrev Means.ports (p : Means R C) : SeparatedConstantPair M R :=
  ⟨p.Λ, fun c => let ⟨z, n, ne, h⟩ := exists_lagrange p.disjoint p.subset c; ⟨z, n, ne, fun c b => h _ c (p.root c b)⟩⟩

theorem exists_means (p : I → Means R C) : ∃ p' : Means R (.trans (fun _ => C) L), ∀ c b, (p'.Λ c).app b = L.lim b b fun q => ((p q).Λ c).app b := by
  obtain ⟨T, -, eT⟩ := (𝒰.eventually_exists_mem_iff (P := fun T q => (p q).T = T) (Set.finite_Iic fun _ => Finset.Icc 1 R)).1 (.of_forall fun q => ⟨_, (p q).subset, rfl⟩)
  obtain ⟨q₀, rfl⟩ := eT.exists
  choose Λ e using fun c => L.hom fun q => (p q).Λ c
  refine ⟨⟨Λ, (p q₀).T, (p q₀).disjoint, (p q₀).subset, fun c b => ?_, fun c a b u => ?_⟩, e⟩
  · rw [e]
    suffices ∀ f : I → Module.End Y.Cᵐᵒᵖ (M.obj b), (∀ᶠ q in 𝒰, f q = 0) → limEnd L b f = 0 from
      (map_roots (limEnd L b) (fun q => (((p q).Λ c).app b).hom) _).trans (this _ (eT.mono fun q e => by rw [← e, Polynomial.aeval_pi_apply₂, (p q).root]))
    intro f z
    have := tendsto_nhds_unique_of_eventuallyEq (L.rank (a := fun _ => b) (b := fun _ => b) fun q (_ _ : Unit) => ModuleCat.ofHom (f q)) (tendsto_const_nhds (x := 0))
      (z.mono fun q e => by simp [mapRank, e, LinearMap.pi_zero])
    replace this := Model.eq_zero_of_null (f := .id) ((ofReal_dim ..).symm.trans ((congrArg _ this).trans ENNReal.ofReal_zero)) bot_le
    exact LinearMap.ext fun v => by simpa using! congrFun (this ⟨fun _ => v, rfl⟩) ()
  · rw [e, e]; exact (L.comp ..).symm.trans ((congrArg _ (funext fun q => (p q).comm c a b u)).trans (L.comp ..))

end

variable (ι κ M) in
structure Diagram where
  (src tgt : κ → ι)
  t : κ → Deg H
  g (j : κ) : Shifted M (t j)

structure Matched (D : Diagram ι κ M₀) (a b : ι → Deg H) (φ : X.E n₀) (R : ℕ) (S : Set Y.Ring) (η : ℝ) extends Means R C where
  Z (i : ι) : Submodule Y.Cᵐᵒᵖ (Bool → M.obj (a i))
  A (i : ι) : Submodule Y.Cᵐᵒᵖ (Bool → M.obj (b i))
  fills (i c) : Model.dim M (a i) - η ≤ dim ((Z i).map (.proj c)) ⊥
  graph (i) : dim (A i) ⊥ ≤ Model.dim M (b i) + η
  mem (j) : ∀ s ∈ S, ∀ l ≤ R, ∀ v ∈ Z (D.src j), toMeans.ports.move (a (D.tgt j)) _ (s * scalar Y (l • φ)) l (fun c => (shifted C (D.g j)).app _ _ (v c)) ∈ A (D.tgt j)

variable {C L} [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y'.C (M'.obj a)]

set_option maxHeartbeats 1000000 in
theorem nonempty_limit {D : Diagram ι κ M₀} {a b φ U S B} {f : Deg H} (sp : L.Spans U S B) (sub : S ⊆ Y'.all.sec U) (le : ∀ i, U ≤ (b i - (a i + f)).1)
    (deg : ∀ l ≤ R, ∀ p, X.val n₀ p (l • φ) ≤ f.1 p) (same : ∀ a, Model.dim M' a = Model.dim M a) (h : ∀ᶠ q in 𝒰, Nonempty (Matched C D a b φ R (combs (B q)) η)) :
    Nonempty (Matched (.trans (fun _ => C) L) D a b φ R S η) := by
  obtain ⟨q₀, k⟩ := h.exists
  have (q : I) : ∃ r, Nonempty (Matched C D a b φ R (combs (B r)) η) ∧ (Nonempty (Matched C D a b φ R (combs (B q)) η) → r = q) :=
    (em _).elim (⟨q, ·, fun _ => rfl⟩) fun n => ⟨q₀, k, (n · |>.elim)⟩
  choose r p e using this
  replace p q := (p q).some
  obtain ⟨p', eΛ⟩ := exists_means L fun q => (p q).toMeans
  let w (i) (s : Y'.Ring) l (v : Bool → M'.obj (a i)) := p'.ports.move (a i) (b i) (s * scalar Y' (l • φ)) l v
  let V (i q) := ⨅ (s : combs (B q)) (l : Set.Iic R), ((p q).A i).comap ((p q).ports.move (a i) _ (s * scalar Y (l.1 • φ)) l)
  refine ⟨p', fun i => limit L fun q => (p q).Z i, fun i => span _ {x | ∃ s ∈ S, ∃ l ≤ R, ∃ v ∈ limit L (V i), w i s l v = x},
    fun i c => le_dim_limit L (.of_forall fun q => same _ ▸ (p q).fills i c), fun i => dim_span_le fun γ _ x m => ?_,
    fun j s m l le v k => Submodule.subset_span ⟨s, m, l, le, _, mem_limit k (fun _ _ => C.lim _ _ fun _ => ModuleCat.ofHom ((D.g j).app _ _)) (h.mono fun q h y m => ?_), rfl⟩⟩
  swap
  · simp only [V, Submodule.mem_iInf]; exact fun s l => (p q).mem j s (by rw [e q h]; exact s.2) l l.2 y m
  choose s ms l lR v mv ex using m
  obtain ⟨t, mem, eq⟩ := sp.out ms
  obtain ⟨τ, eq⟩ := eq _ _ (le i)
  refine le_trans (dim_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_)) le_rfl)
    ((dim_map_le (f := τ.inv.hom.compLeft Bool) bot_le _).trans (dim_limit_le L (V := fun q => (p q).A i) (.of_forall fun q => same _ ▸ (p q).graph i)))
  refine ⟨fun c => τ.hom (x k c), ?_, by ext; simp⟩
  have small : ∀ p, X.val n₀ p (l k • φ) ≤ (a i + f - a i).1 p := by rw [add_sub_cancel_left]; exact deg _ (lR k)
  refine Eq.subst (motive := (· ∈ limit L _)) (funext fun c => ?_) (mem_limit (mv k) (fun q c =>
    (mul M (a i) (a i + f) (scalar Y (l k • φ)) ≫ ModuleCat.ofHom ((((p q).Λ c).app (a i + f)).hom ^ l k)) ≫ mul M (a i + f) (b i) (t q k)) (.of_forall fun q y m => ?_))
  · have pow : L.lim (a i + f) (a i + f) (fun q => ModuleCat.ofHom ((((p q).Λ c).app _).hom ^ l k)) = ModuleCat.ofHom (((p'.Λ c).app _).hom ^ l k) :=
      ModuleCat.hom_ext ((map_pow (limEnd L _) (fun q => (((p q).Λ c).app _).hom) _).trans (by rw [eΛ]; rfl))
    erw [L.comp (b := a i + f), L.comp (b := a i + f), pow, L.scalar small, ← eq, ← ex]
    exact congrArg τ.hom (mul_move p'.ports (scalar_mem Y' small) (Y'.sec_le (le i) (sub (ms k))) _ c)
  · simp only [V, Submodule.mem_iInf] at m
    exact Eq.subst (motive := (· ∈ (p q).A i)) (funext fun c => (mul_move _ (scalar_mem Y small) (Y.sec_le (le i) (combs_le (sp.mem q) (mem q k))) _ c).symm)
      (m ⟨_, mem q k⟩ ⟨_, lR k⟩)

end FormsAsCovers.Summit.Products.Roofs
