import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Defs

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (lin_left)

set_option maxHeartbeats 800000

variable {Λ V V' ι K R₂ : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Fintype ι] [DecidableEq ι] [OpField K] [OpField R₂] {d k : ℕ} [NeZero d]
  {X : Polarised K Unit d} {G : Gauge Λ}

abbrev preimages (J : Joint X.Lim Λ k) (π : Rep X.Lim) (a : ℚ) (θ : X.Lim) (j : Bool) (t : ℚ) : Submodule Λ (Unit → J.W) :=
  (spans (J.side true) π (givenRows (J.side j)) (t + a)).comap (entrywise Unit (J.side true) (π t (t + a) (ev θ)))

theorem eventually_mixes {J : Joint X.Lim Λ k} {F ν δ τ w θ} (h : J.MixesInside G w θ F ν δ) (pos : 0 ≤ w) (fin : F.Finite)
    (low : ∀ p ∈ F, p.src + w ≤ τ ∧ p.tgt + w ≤ τ) : ∀ᶠ μ in largeModelsFilter X τ, μ.ν = ν →
    ∃ (n : ℕ) (r : ℚ → Fin k) (z : ℚ → Fin n → Fin k → consts X.Lim), ∀ p ∈ F, p ∈ μ.𝓡.letters ∧
      Linked G (fun a b s => entrywise Unit (J.side true) (μ.π a b (ev s))) (preimages J μ.π w θ)
        (fun t => flatSpan (J.side true) (r t) (z t)) (.ofReal (μ.ν * δ)) p := by
  obtain ⟨μ, n, r, z, rfl, mθ, rows, off, h⟩ := h
  filter_upwards [eventually_le_tau τ, eventually_ring_of_large (fin.eventually_all.2 fun p m => Graded.eventually_mem (μ.is.le _ (h p m).1)),
    eventually_ring_of_large (eventually_all.2 fun j => eventually_all.2 fun r => eventually_all.2 fun i => Graded.eventually_mem (μ.is.le _ (rows j r i))),
    eventually_ring_of_large (Graded.eventually_mem (μ.is.le _ mθ))] with μ' top has rows' mθ' scale
  let 𝓡 := common μ.𝓡 μ'.𝓡
  obtain ⟨α, β, x, y, -, sum, inv⟩ := exists_copies (𝓡 := 𝓡) (n := n) (τ := min μ.τ τ) (μ.is.mono fun _ => inf_le_left) (scale ▸ μ'.is.mono fun _ => inf_le_right) inf_le_left
    (inf_le_right.trans top)
  refine ⟨n + 1, r, fun t i l => α i t * z t l, fun p m => ⟨has p m, ?_⟩⟩
  let M := J.side true
  let a (t i) : J.W →ₗ[Λ] Unit → J.W := .pi fun _ => J.const (α i t)
  let b (t i) : (Unit → J.W) →ₗ[Λ] J.W := J.const (β i t) ∘ₗ .proj ()
  have key (t) {A B A' B'} (l : G A B ≤ .ofReal (μ.ν * δ)) (x : ∀ i, A' ≤ Submodule.comap (b t i) A) (y : ∀ i, B ≤ Submodule.comap (a t i) B') : G A' B' ≤ .ofReal (μ'.ν * δ) := by
    refine (gauge_copies (a t) (b t) (fun ξ => funext fun _ => ?_) x y).trans ?_
    · simpa [a, b] using congr(J.const $(sum t) (ξ ()))
    grw [l, scale, mul_assoc, ← Nat.cast_succ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Fintype.card_fin]
  have nat (j) {t} (l : t ≤ min μ.τ τ) := natural_spans (M := J.side j) (𝓡 := 𝓡) (A := givenRows (J.side j)) (fun c m => ⟨μ.full c m, μ'.full c m⟩)
    (forall_mem_range.2 fun r _ i => ⟨rows j r i, rows' j r i⟩) l
  have both (t) : ev θ ∈ 𝓡.sec (t + w - t) := (add_sub_cancel_left t w).symm ▸ ⟨μ.full.move even mθ, μ'.full.move even mθ'⟩
  have up (j i) {t} (l : t + w ≤ min μ.τ τ) {ξ} (m : J.const (μ.π t (t + w) (ev θ)) ξ ∈ Layer.rel J.const μ.π J.deg (J.q j) (coeffs M) (t + w)) :
      a t i ξ ∈ preimages J μ'.π w θ j t :=
    Submodule.mem_comap.2 <| mem_of_eq_of_mem (funext fun _ => by simpa only [map_mul] using! congr(J.const $((x i).comm (both t) l) ξ).symm)
      (nat j l (x i) (fun _ => J.const (μ.π t (t + w) (ev θ)) ξ) ((mem_givenRows (J.side j)).2 m))
  have into (t i) : (coeffs M (r t)).map (lin J.const (z t)) ≤ (flatSpan M (r t) fun i l => α i t * z t l).comap (a t i) :=
    Submodule.map_le_iff_le_comap.2 fun w m => Submodule.mem_iSup_of_mem i ⟨w, m, funext fun _ => (lin_left ..).symm⟩
  have back (j) {t} (l : t ≤ min μ.τ τ) : (flatSpan M (r t) fun i l => α i t * z t l) ≤ ((coeffs M (r t)).map (lin J.const (z t))).comap (b t j) :=
    iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun w m => by
      have e (s) : β j t * (α i t * z t s) = if j = i then z t s else 0 := by simpa only [mul_assoc, ite_mul, off t s, zero_mul] using congrArg (· * z t s) (inv t l i j)
      change J.const (β j t) (lin J.const (α i t * z t ·) w) ∈ (coeffs M (r t)).map (lin J.const (z t))
      simp only [lin_left, e]; split_ifs; exacts [⟨w, m, rfl⟩, ⟨0, zero_mem _, by simp [lin_apply]⟩]
  obtain ⟨mem, l, l', h⟩ := h p m
  have l₁ := le_min l (low p m).1; have l₂ := le_min l' (low p m).2
  replace l := (le_add_of_nonneg_right pos).trans l₁; replace l' := (le_add_of_nonneg_right pos).trans l₂
  have comm (i) {t t' s} (m : s ∈ 𝓡.sec (t' - t)) (l : t' ≤ min μ.τ τ) (ξ) : J.const (μ.π t t' s) (b t i ξ) = b t' i (entrywise Unit M (μ'.π t t' s) ξ) := by
    simpa only [map_mul] using! congr(J.const $((y i).comm m l) (ξ ())).symm
  refine ⟨key p.tgt h.defect (fun i => ?_) fun i => sup_le (fun _ m => Submodule.mem_sup_left (into _ i m)) fun _ m => Submodule.mem_sup_right ⟨up _ i l₂ m.1, up _ i l₂ m.2⟩,
    fun j => key p.src (h.total j) (fun i => ?_) fun i => sup_le (fun _ m => Submodule.mem_sup_left (into _ i m)) fun _ m => Submodule.mem_sup_right (up j i l₁ m),
    fun j => key p.tgt (h.single j) (fun i ξ m => ⟨back i l' m.1, Submodule.mem_comap.2 <| mem_of_eq_of_mem (comm i (both _) l₂ ξ)
      ((mem_givenRows (J.side j)).1 (nat j l₂ (y i) _ m.2))⟩) fun i _ => up _ i l₂⟩
  · rintro _ ⟨ξ, k, rfl⟩; exact ⟨_, back i l k, comm i (s := ev p.val) ⟨μ.full.move even mem, μ'.full.move even (has p m)⟩ l' ξ⟩
  · rintro _ ⟨ξ, rfl⟩; exact ⟨_, comm i (s := ev 1) (by rw [map_one]; exact 𝓡.one_mem' _) l ξ⟩

section
variable {U I : Submodule Λ V} {e : V →ₗ[Λ] V} {ψ : V →ₗ[Λ] V'} {δ : ℝ≥0∞}

theorem push_le {A B : Submodule Λ V} {A' B'} (f : V →ₗ[Λ] V') (h : G A B ≤ δ) (a : A' ≤ A.map f) (b : B ≤ .comap f B') : G A' B' ≤ δ :=
  (G.mono a (Submodule.map_le_iff_le_comap.2 b)).trans ((G.map_le ..).trans h)

theorem formula_le {R : Type} [Sections R] {act : ℚ → ℚ → R → Module.End Λ V} {Z Rel T s u l e} (x : Linked G act Z Rel δ ⟨T, u, l⟩) (y : Linked G act Z Rel δ ⟨s, u, e⟩)
    (one : ∀ ξ, act s u e (act s s 1 ξ) = act s u e ξ) (left : ∀ j, Z j s ≤ (Z j u).comap (act s u e)) (j) :
    G (Rel T ⊓ ((act s u e).range ⊔ Z j u).comap (act T u l)) (((act s u e).range ⊔ Z (!j) u).comap (act T u l)) ≤ δ + (δ + δ + δ) := by
  have both (j) : Z true u ⊓ Z false u ≤ Z j u := by cases j <;> simp
  have near : G ((act s u e).range ⊔ Z j u) ((Rel s).map (act s u e) ⊓ (Rel u ⊔ Z true u ⊓ Z false u) ⊔ Z j u) ≤ δ + δ :=
    (G.triangle _ ((Rel s).map (act s u e) ⊔ Z j u) _).trans (add_le_add ((Fixed.le_of_sup G (sup_le_sup_left le_sup_right _)).trans
      (push_le (act s u e) (y.total j) (by rintro _ ⟨ξ, rfl⟩; exact ⟨_, ⟨ξ, rfl⟩, one ξ⟩)
        (sup_le (fun ξ m => Submodule.mem_sup_left ⟨ξ, m, rfl⟩) fun _ m => Submodule.mem_sup_right (left j m))))
      ((G.sup_sup ..).trans ((add_le_add ((G.self_inf ..).trans_le y.defect) (G.self _).le).trans_eq (add_zero _))))
  rw [← G.map_left, ← Submodule.map_inf_eq_map_inf_comap]
  refine (Fixed.through G _ _ _).trans (add_le_add ((G.mono_left inf_le_left).trans x.defect) ((Fixed.through G _ _ _).trans
    (add_le_add ((G.mono_left (inf_le_left.trans inf_le_right)).trans near) ((Fixed.le_of_sup G fun ξ m => ?_).trans ((G.anti_right le_sup_right).trans (x.single j))))))
  obtain ⟨p, i, q, k, rfl⟩ := Submodule.mem_sup.1 m.2
  obtain ⟨r, a, b, c, rfl⟩ := Submodule.mem_sup.1 ((Submodule.add_mem_iff_right _ i.2).1 m.1.2)
  rw [add_left_comm]
  exact Submodule.add_mem_sup ⟨a, (Submodule.add_mem_iff_left _ (both j c)).1 k⟩ (Submodule.add_mem_sup (LinearMap.map_le_range i.1) (both _ c))

theorem single_le {N Z Z' F F'} {C C' D : Submodule Λ V'} (le : I ≤ U) (bot : ∀ ξ ∈ U.map e, ψ ξ ∈ C → ξ ∈ Z) (bot' : ∀ ξ ∈ U.map e, ξ ∈ Z' → ψ ξ ∈ C') (a : N ≤ F) (b : N ≤ F')
    (stable : G (I.map e) (I ⊔ N) ≤ δ) (link : G (I ⊓ F) F' ≤ 5 * δ) (near : G (U.map e ⊓ Z) F ≤ 0) (near' : G (U.map e ⊓ F') Z' ≤ δ) (tiny : G D C ≤ δ) :
    G ((I.map e).map ψ ⊓ D) C' ≤ 8 * δ := by
  replace le : I.map e ≤ U.map e := Submodule.map_mono le
  replace link : G (I.map e ⊓ F) F' ≤ δ + 5 * δ := by
    refine (Fixed.through G _ (I ⊔ N) _).trans (add_le_add ((G.mono_left inf_le_left).trans stable) ((Fixed.le_of_sup G fun ξ m => ?_).trans link))
    obtain ⟨x, i, y, j, rfl⟩ := Submodule.mem_sup.1 m.2
    exact Submodule.add_mem_sup ⟨i, (Submodule.add_mem_iff_left _ (a j)).1 m.1.2⟩ (b j)
  rw [show 8 * δ = δ + (0 + (δ + 5 * δ + δ)) by ring]
  refine (Fixed.through G _ C _).trans (add_le_add ((G.mono_left inf_le_right).trans tiny) ((G.mono_left (inf_le_inf_right _ inf_le_left)).trans ?_))
  rw [Submodule.map_inf_eq_map_inf_comap, G.map_left]
  refine (Fixed.through G _ F _).trans (add_le_add (le_trans (G.mono_left ?_) near) ((Fixed.through G _ F' _).trans
    (add_le_add (le_trans (G.mono_left ?_) link) (le_trans (Fixed.le_of_inf G ?_ ?_) near'))))
  exacts [fun ξ m => ⟨le m.1, bot ξ (le m.1) m.2⟩, fun _ m => ⟨m.1.1, m.2⟩, fun _ m => ⟨le m.1.1.1, m.2⟩, fun ξ m => bot' ξ (le m.1.1.1)]

end

theorem IsFlat.map {Ω : Type} {M : Presentation X.Lim Λ k} {U} (c) : IsFlat M U → IsFlat M (U.map (entrywise Ω M c))
  | ⟨ι, _, src, z, e⟩ => ⟨ι, ‹_›, src, (c * z · · ·), by simp only [e, Submodule.map_iSup, map_lin]⟩

theorem IsFlat.spread {M : Presentation X.Lim Λ k} {U} : IsFlat M U → IsFlat M (U.map (Robustness.spread Λ ι M.W))
  | ⟨ι, _, src, z, e⟩ => ⟨ι, ‹_›, src, fun i _ => z i (), by simp only [e, Submodule.map_iSup, ← Submodule.map_comp]; rfl⟩

variable [NeZero k] {J : Joint X.Lim Λ k} {μ : ScaledLengthModel X} {a T τ : ℚ} {θ : X.Lim} {x : X.Lim → R₂} {𝓢 : Graded (ℚ × ℚ) R₂} {Φ Φ' : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim} {B : ℝ}
  {κ : ℚ → (consts X.Lim)ˣ}

local notation "ϵ" => entrywise Unit (J.side true)

omit [NeZero k] in
theorem formula_inside {f : Formula X.Lim} {Rel δ} (scalar : od θ = ev θ) (mem : θ ∈ μ.𝓡.sec a) (rows : ∀ j, ∀ x ∈ givenRows (J.side j), x.In μ.𝓡) (o : f.Over μ.𝓡 T)
    (one : Linked G (fun a b s => ϵ (μ.π a b (ev s))) (preimages J μ.π a θ) Rel δ ⟨T, f.tgt, f.L⟩)
    (two : Linked G (fun a b s => ϵ (μ.π a b (ev s))) (preimages J μ.π a θ) Rel δ ⟨f.src, f.tgt, f.E⟩) (j) :
    G ((Rel T).map (ϵ (μ.π T (T + a) (od θ))) ⊓ f.val (inside (J.side j) a θ μ.π) T) (f.val (inside (J.side !j) a θ μ.π) T) ≤ 5 * δ := by
  have mθ (t) : od θ ∈ μ.𝓡.sec (t + a - t) := μ.full.move odd (by rwa [add_sub_cancel_left])
  have high {t t' s} (m : s ∈ μ.𝓡.sec (t' - t)) : s ∈ μ.𝓡.sec (t' + a - (t + a)) := by rwa [add_sub_add_right_eq_sub]
  have comm {t t' s} (m : s ∈ μ.𝓡.sec (t' - t)) (ξ) : ϵ (μ.π t' (t' + a) (ev θ)) (ϵ (μ.π t t' (ev s)) ξ) = ϵ (μ.π (t + a) (t' + a) (ev s)) (ϵ (μ.π t (t + a) (od θ)) ξ) := by
    rw [← scalar, entrywise_mul, entrywise_mul, ← μ.is.isRep.mul (s' := ev s) (mθ _) (μ.full.move even m), ← μ.is.isRep.mul (s := ev s) (μ.full.move even (high m)) (mθ _),
      (Variety.commute_evenEmbedding_oddEmbedding ..).eq]
  have eq (j) : (f.val (inside (J.side j) a θ μ.π) T).comap (ϵ (μ.π T (T + a) (od θ))) =
      ((ϵ (μ.π f.src f.tgt (ev f.E))).range ⊔ preimages J μ.π a θ j f.tgt).comap (ϵ (μ.π T f.tgt (ev f.L))) := by
    refine Submodule.ext fun ξ => Submodule.mem_sup.trans (Iff.trans ⟨?_, ?_⟩ Submodule.mem_sup.symm)
    · rintro ⟨_, ⟨_, ⟨ζ, -, rfl⟩, rfl⟩, z, m, e⟩
      refine ⟨_, ⟨ζ, rfl⟩, _, Submodule.mem_comap.2 (mem_of_eq_of_mem ?_ m), add_sub_cancel ..⟩
      rw [map_sub, comm o.1, comm o.2]; exact sub_eq_of_eq_add' e.symm
    rintro ⟨_, ⟨ζ, rfl⟩, z, m, e⟩
    exact ⟨_, ⟨_, ⟨ζ, trivial, rfl⟩, (comm o.2 ζ).symm⟩, _, m, (map_add ..).symm.trans ((congrArg _ e).trans (comm o.1 ξ))⟩
  have key := formula_le one two (fun ξ => by rw [entrywise_mul, map_one, μ.is.isRep.mul_one (s := ev _) (μ.full.move even o.2)])
    (fun j ξ m => Submodule.mem_comap.2 (Submodule.mem_comap.2 (by rw [comm o.2, scalar]; exact μ.stable (M := J.side true) (rows j) (high o.2) m))) j
  rw [← eq, ← eq] at key
  exact (push_le _ key (Submodule.map_inf_eq_map_inf_comap ..).le le_rfl).trans ((le_self_add (b := δ)).trans_eq (by ring))

variable (ι J μ a T θ Φ κ) in
abbrev lifted (Rel : Submodule Λ (Unit → J.W)) (t : ℚ) : Submodule Λ (ι → J.W) :=
  (((Rel.map (ϵ (μ.π T (T + a) (od θ)))).map (ϵ (μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1))))).map (ϵ (κ t))).map (spread Λ ι J.W)

theorem joined {E : ι → Set _} {D : Bool → _} {Rel δ y} {p : Letter X.Lim} {f : Formula X.Lim} (h : ∀ j, Sees x 𝓢 Φ Φ' (J.side j) a θ T τ B μ κ) (scalar : od θ = ev θ)
    (low : p.src ≤ τ) (low' : p.tgt ≤ τ) (sub : ∀ i, ∀ p ∈ E i, p ∈ 𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2) (my : y ∈ 𝓢.sec ((p.tgt, T) - (p.src, T)))
    (acts : κ p.tgt * μ.π (T + a) (T + a) (ev (Φ (p.src, T) (p.tgt, T) y)) = μ.π p.src p.tgt (ev p.val) * (κ p.src * μ.π (T + a) (T + a) (ev (Φ (p.src, T) (p.src, T) 1))))
    (o : f.Over μ.𝓡 T)
    (link : ∀ q ∈ ({⟨T, T, Φ (p.src, T) (p.tgt, T) y⟩, ⟨T, T, Φ (p.tgt, T) (p.tgt, T) 1⟩, ⟨T, f.tgt, f.L⟩, ⟨f.src, f.tgt, f.E⟩} : Set _),
      Linked G (fun a b s => ϵ (μ.π a b (ev s))) (preimages J μ.π a θ) Rel δ q)
    (near : ∀ j, let N := inside (J.side j) a θ μ.π; let Z := ⨅ i, ((N.box Φ).cut (E i)).bot (p.tgt, T)
      G ((N.box Φ).part (p.tgt, T) ⊓ Z) (f.val N T) ≤ 0 ∧ G ((N.box Φ).part (p.tgt, T) ⊓ f.val N T) Z ≤ δ)
    (tiny : ∀ j, let C := ⋃ i, Row.single i '' blurRows x Φ' (J.side j) a θ T (E i); C ⊆ D j ∧ G (spans (J.side true) μ.π (D j) p.tgt) (spans (J.side true) μ.π C p.tgt) ≤ δ) :
    Joined G (fun a b s => entrywise ι (J.side true) (μ.π a b (ev s))) (spans (J.side true) μ.π {Row.diag ι (seed k x Φ' a θ T)}) (fun j => spans (J.side true) μ.π (D j))
      (lifted ι J μ a T θ Φ κ (Rel T)) (8 * δ) p := by
  let ψ (t) := spread Λ ι J.W ∘ₗ ϵ (κ t)
  let C (j) := spans (J.side true) μ.π (⋃ i, Row.single i '' blurRows x Φ' (J.side j) a θ T (E i))
  let e (t) := ϵ (μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1)))
  let ϑ := ϵ (μ.π T (T + a) (od θ))
  let N (j) := spans (J.side true) μ.π (givenRows (J.side j))
  let Z (j t) : Submodule Λ (Unit → J.W) := ⨅ i, (((inside (J.side j) a θ μ.π).box Φ).cut (E i)).bot (t, T)
  have rep := μ.is.isRep; have maps := (h true).maps
  have mθ : od θ ∈ μ.𝓡.sec (T + a - T) := μ.full.move odd (by rw [add_sub_cancel_left]; exact (h true).mem)
  have bot (j) {t} (l : t ≤ τ) (ξ) (m : ξ ∈ ((⊤ : Submodule Λ _).map ϑ).map (e t)) : ψ t ξ ∈ C j t ↔ ξ ∈ Z j t :=
    (mem_spans_pi μ.is.isRep).trans ((forall_congr' fun i => (h j).mem_rows (ξ := ξ) l (sub i) m).trans (Submodule.mem_iInf _).symm)
  have up (j) {ξ} (m : ξ ∈ preimages J μ.π a θ j T) : ϑ ξ ∈ N j (T + a) := by simp only [ϑ, scalar]; exact m
  have kills (j) {t} (l : t ≤ τ) {ξ} (m : ξ ∈ preimages J μ.π a θ j T) : ψ t (e t (ϑ ξ)) ∈ spans (J.side true) μ.π (D j) t := spans_mono (tiny j).1 <| (bot j l _ ⟨_, ⟨ξ, trivial, rfl⟩, rfl⟩).2 <|
    (Submodule.mem_iInf _).2 fun _ => Submodule.mem_sup_left ((h j).laws.bot (maps.mem (𝓢.one_mem' (t, T))) _ (up j m))
  have into (t) {ξ} (m : ξ ∈ Rel T) : ψ t (e t (ϑ ξ)) ∈ lifted ι J μ a T θ Φ κ (Rel T) t := ⟨_, ⟨_, ⟨_, ⟨ξ, m, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have high {s} (m : s ∈ μ.𝓡.sec (T - T)) : ev s ∈ μ.𝓡.sec (T + a - (T + a)) := μ.full.move even (by rwa [add_sub_add_right_eq_sub])
  have comm {s} (m : s ∈ μ.𝓡.sec (T - T)) (ξ) : ϑ (ϵ (μ.π T T (ev s)) ξ) = ϵ (μ.π (T + a) (T + a) (ev s)) (ϑ ξ) := by
    simp only [ϑ]; rw [entrywise_mul, entrywise_mul, ← rep.mul (s' := ev s) mθ (μ.full.move even m), ← rep.mul (high m) mθ, (Variety.commute_evenEmbedding_oddEmbedding ..).eq]
  have small : δ ≤ 8 * δ := le_mul_of_one_le_left' (by norm_num)
  refine ⟨push_le (ψ p.tgt ∘ₗ e p.tgt ∘ₗ ϑ) ((link _ (.inl rfl)).defect.trans small) ?_
      (sup_le (fun _ m => Submodule.mem_sup_left (into _ m)) fun _ m => Submodule.mem_sup_right ⟨kills true low' m.1, kills false low' m.2⟩),
    fun j => push_le (ψ p.src ∘ₗ e p.src ∘ₗ ϑ) (((link _ (.inl rfl)).total j).trans small) ?_
      (sup_le (fun _ m => Submodule.mem_sup_left (into _ m)) fun _ m => Submodule.mem_sup_right (kills j low m)), fun j => ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨ξ, m, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨ξ, m, rfl⟩, congrArg (spread Λ ι J.W) (?_ : ϵ (κ p.tgt) (e p.tgt (ϑ (ϵ (μ.π T T (ev (Φ (p.src, T) (p.tgt, T) y))) ξ))) =
      ϵ (μ.π p.src p.tgt (ev p.val)) (ϵ (κ p.src) (e p.src (ϑ ξ))))⟩
    rw [comm (maps.mem my)]; generalize ϑ ξ = ζ
    simp only [e, entrywise_mul]
    rw [← rep.mul (high (maps.mem (𝓢.one_mem' (p.tgt, T)))) (high (maps.mem my)), ← map_mul, maps.1.one_mul my, acts]
  · rw [spans_diag, (h true).span_seed low]
    rintro _ ⟨_, ⟨_, ⟨_, ⟨ξ, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨ξ, rfl⟩, congrArg (fun ζ => ψ p.src (e p.src ζ)) (?_ : ϑ (ϵ (μ.π T T (ev 1)) ξ) = ϑ ξ)⟩
    simp only [ϑ]; rw [entrywise_mul, map_one, rep.mul_one mθ]
  have val (j) : N j (T + a) ≤ f.val (inside (J.side j) a θ μ.π) T := fun ξ m => Submodule.mem_sup_right ((h j).laws.bot o.1 ξ m)
  have both (j) : N true (T + a) ⊓ N false (T + a) ≤ N j (T + a) := by cases j <;> simp
  refine (G.anti_right (spans_mono (tiny !j).1)).trans ?_
  rw [lifted, ← Submodule.map_comp _ (spread Λ ι J.W)]
  refine single_le (U := .map ϑ ⊤) (e := e p.tgt) (ψ := ψ p.tgt) (Submodule.map_mono le_top) (fun ξ m => (bot j low' ξ m).1) (fun ξ m => (bot (!j) low' ξ m).2) ((both j).trans (val j))
    ((both _).trans (val !j)) (push_le ϑ (link _ (.inr (.inl rfl))).defect ?_ (sup_le (fun ξ m => Submodule.mem_sup_left ⟨ξ, m, rfl⟩) fun _ m =>
      Submodule.mem_sup_right ⟨up true m.1, up false m.2⟩)) (formula_inside scalar (h j).mem (h · |>.rows) o (link _ (.inr (.inr (.inl rfl))))
      (link _ (.inr (.inr (.inr rfl)))) j) (near j).1 (near !j).2 (tiny j).2
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨_, ⟨ξ, m, rfl⟩, comm (maps.mem (𝓢.one_mem' (p.tgt, T))) ξ⟩

end FormsAsCovers.Summit.Robustness.Second
