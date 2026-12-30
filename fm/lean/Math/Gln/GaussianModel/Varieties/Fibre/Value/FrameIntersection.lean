import Gln.GaussianModel.Varieties.Fibre.Value.SmithLength
import Gln.GaussianModel.Varieties.Fibre.FormalJets.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Module RamanujanBound Function Finset Contract Local Local.Value
open Jets (rlen)

variable {A Λ α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring Λ] {G : Local A} {S : Blocks} (L : Layout S G)
  (X : Variety A) [e : Embedded X S] [Jets.Base X] (Q : G.Value Λ) (𝔣 : G.Frame) [G.Has 𝔣]

def action : Action A Λ Q 𝔣.w := ⟨Q.op.comp (G.mat 𝔣), G.filter, fun h => congrArg Q.op (G.mat_congr 𝔣 h)⟩

def evals : L.sec X Q →ₗ[Λ] Fun A Q L.frame.w fun _ => X.A := .pi Q.eval

abbrev forms (c : ℚ) (i : G.I) := X.deg (e.degree fun k => ⌈c * L.u i k⌉)

theorem evals_injective : Injective (evals L X Q) := fun _ _ e => Tens.ext (congr_fun e)

theorem evals_pure (v q) : evals L X Q (Q.pure v q) = (action Q L.frame).pure v.1 q := funext fun l => Q.eval_pure l v q

theorem forms_nat (b : ℕ) : forms L X b = fun i => X.deg (b • e.unit (L.u i)) := funext fun i => congrArg X.deg (by simpa using L.degree_int X b i)

theorem small_forms {H} (a : (e.bounds L.u).Adm H) : Contract.Small L.frame fun i => (H i : Set X.A) := by
  obtain ⟨g, c, l, le⟩ := a
  obtain ⟨C, h⟩ := Jets.exists_basis X c
  choose β b h using fun i => h _ (L.pos i) _ (l i)
  exact small_of_card (fun i k => (b i k).1) (C := C) (fun i => by rw [L.card]; exact h i) fun i x m =>
    (Submodule.mem_span_range_iff_exists_fun A).2 ⟨_, Jets.sum_coord (b i) (le i m)⟩

theorem adm_forms (c) : (e.bounds L.u).Adm (forms L X c) := Bounds.mono _ (L.adm_between X 0 c) fun i => by simp [Layout.between]

variable {L X} in
def toVec {c} {v : ∀ i, L.frame.w i → X.A} (m : ∀ i u, v i u ∈ forms L X c i) : Vec (fun _ => X.A) L.frame (e.bounds L.u) := ⟨v, fun _ a =>
  have ⟨J, _, x, h⟩ := small_forms L X (Bounds.mul _ a (adm_forms L X c))
  ⟨J, ‹_›, x, by rintro i _ ⟨t, n, u, rfl⟩; exact h i (Submodule.mul_mem_mul n (m i u))⟩⟩

theorem exists_forms (c) : ∃ n, Nonempty (Coords (Fin n) L.frame.w (forms L X c)) :=
  have ⟨_, h⟩ := Layout.exists_based X c; have ⟨_, b, l⟩ := h L; ⟨_, exists_coords b.vec b.cov b.mem b.sum l⟩

theorem map_top (c) : (L.top X Q ⊤ c).map (evals L X Q) = (action Q L.frame).span (forms L X c) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun s m => ?_) <| Action.span_le _ fun v m q =>
    ⟨Q.pure (toVec m) q, pure_mem (fun _ _ => id) trivial fun i u => Submodule.subset_span (m i u), funext fun l => Q.eval_pure l ..⟩
  obtain ⟨C, h⟩ := Layout.exists_based X c
  obtain ⟨β, b, l⟩ := h L
  obtain ⟨v, l, mem, h⟩ := b.exists_coords (n := ⌈C⌉₊) fun i => Nat.cast_le.1 ((l i).trans (by push_cast; gcongr; exact Nat.le_ceil C))
  rw [← h Q s m.2]
  exact sum_mem fun j _ => Set.mem_of_eq_of_mem (s := (action Q L.frame).span (forms L X c)) (evals_pure L X Q (v j) _)
    (Action.pure_mem _ (fun i u => (Submodule.span_eq _).le (mem j i u)) _)

theorem card_power (w i) : Fintype.card ((L.power w).w i) = S.vol (L.u i ·) ^ w.length := by
  induction w with
  | nil => simp
  | cons _ _ ih => rw [List.length_cons, pow_succ', ← ih, ← L.card, ← Nat.cast_mul]; exact congrArg _ (Fintype.card_prod ..)

def Coords.mul {I J K P : Type} [Fintype J] [Fintype K] [AddCommGroup P] [Module A P] {v w ι : I → Type} [∀ i, Fintype (v i)] [∀ i, Fintype (w i)] {W : I → Submodule A P}
    (c : Coords J v W) (d : Coords K w fun i => (⊤ : Submodule A (ι i → A))) : Coords (J × K) (fun i => v i × w i) fun i => .pi .univ fun _ : ι i => W i where
  vec j i u p := d.vec j.2 i u.2 p • c.vec j.1 i u.1
  cov j i u := d.cov j.2 i u.2 ∘ₗ (c.cov j.1 i u.1).compLeft _
  mem _ _ _ _ _ := Submodule.smul_mem _ _ (c.mem ..)
  sum i f m := funext fun p => .trans (by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_smul, Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => sum_comm.trans <| sum_congr rfl fun u _ => by
      simp only [← sum_smul]; exact congrArg (· • _) (by simpa using congr($(d.sum i ((c.cov j i u).compLeft _ f) trivial) p))) (c.sum i _ (m p trivial))

variable [BigLength Λ] [Fintype α]

def sliced {ι : G.I → Type} (N : Submodule Λ (α → Fun A Q L.frame.w fun _ => X.A)) : Submodule Λ (α → Fun A Q (L.frame.mul 𝔣).w (ι · → X.A)) :=
  ⨅ k : Cov (ι · → A) 𝔣, N.comap (.compLeft (.funLeft Λ Q fun l i u => k i u.2 ∘ₗ (l i u.1).compLeft _) α)

set_option maxHeartbeats 400000 in
theorem meet_eq {b : ℕ} {N : Submodule Λ (α → Fun A Q L.frame.w fun _ => X.A)} (le : ∀ s ∈ N, ∀ a, s a ∈ (action Q L.frame).span (forms L X b)) {E : Ord X}
    {F : ∀ i, Submodule A (Word X (L.u i) E.word → X.A)} (eq : ∀ i, E.deg (L.u i) b = F i) (split : ∀ i, ∃ π : End A _, LinearMap.IsProj (F i) π) :
    L.meet X Q (N.comap ((evals L X Q).compLeft α)) b E =
      rlen Λ ↥(Submodule.pi .univ (fun _ => (action Q (L.frame.mul (L.power E.word))).span F) ⊓ sliced L X Q (L.power E.word) N) := by
  classical
  let P i := Word X (L.u i) E.word → A
  let V := (L.sec X Q).toValue.pi α
  let θ := action Q (L.frame.mul (L.power E.word))
  obtain ⟨C, -, size⟩ := exists_card_word X E.word
  replace size (i) := (size _ (L.pos i)).trans_eq (congrArg _ (card_power L E.word i).symm)
  have one (i) (p : P i) : ∑ k, p k • Pi.single k 1 = p := (pi_eq_sum_univ' p).symm
  let B : Based (P := P) (L.power E.word) (.all fun _ => A) (fun _ => .univ) fun i => Word X (L.u i) E.word := ⟨fun _ k => Pi.single k 1, fun _ k => .proj k, by simp,
    fun _ _ _ => by convert! Pi.single_apply .., fun i p _ => one i p, fun _ _ => small_of_card _ size fun i p _ => (Submodule.mem_span_range_iff_exists_fun A).2 ⟨p, one i p⟩⟩
  obtain ⟨n, ⟨c⟩⟩ := exists_forms L X b
  obtain ⟨d⟩ := exists_coords (E := fun _ => ⊤) B.vec B.cov B.mem B.sum size
  let cov (l : Cov (fun _ => X.A) L.frame) (k : Cov P (L.power E.word)) (i) (u : (L.frame.mul (L.power E.word)).w i) := k i u.2 ∘ₗ (l i u.1).compLeft _
  let vec (v : ∀ i, L.frame.w i → X.A) (x : ∀ i, (L.power E.word).w i → P i) (i) (u : (L.frame.mul (L.power E.word)).w i) (p) := x i u.2 p • v i u.1
  let W i := Submodule.pi .univ fun _ : Word X (L.u i) E.word => forms L X b i
  have sub (i) : F i ≤ W i := fun f m p _ => by rw [forms_nat]; simpa using ((eq i).ge m).2 p
  let K : Coords (Fin n × Fin ⌈C⌉₊) (L.frame.mul (L.power E.word)).w W := c.mul d
  let D : V.Tens P (L.power E.word) (.all fun _ => A) →ₗ[Λ] Cov P (L.power E.word) → α → Fun A Q L.frame.w fun _ => X.A := .pi fun k => (evals L X Q).compLeft α ∘ₗ V.eval k
  let R : (α → Fun A Q (L.frame.mul (L.power E.word)).w fun i => Word X (L.u i) E.word → X.A) →ₗ[Λ] _ := .pi fun k => .compLeft (.funLeft Λ Q (cov · k)) α
  have pure {v : ∀ i, L.frame.w i → X.A} (m : ∀ i u, v i u ∈ forms L X b i) (x a q) : D (V.pure x (Pi.single a (Q.pure (toVec (L := L) (X := X) (v := v) m) q))) = R (Pi.single a (θ.pure (vec v x.1) q)) := by
    funext k a' l
    change Q.eval l (V.eval k _ a') = (Pi.single a _ : α → Fun A Q _ _) a' (cov l k)
    rw [V.eval_pure]
    obtain rfl | n := eq_or_ne a' a
    swap; simp [V, n]
    simp only [V, RingHom.comp_apply, piHom_apply, Pi.single_eq_same]
    refine (eval_op ..).trans ?_
    rw [eval_pure, ← End.mul_apply, ← map_mul, ← mat_kronecker]
    refine congrArg (Q.op <| G.mat _ ·) (funext₃ fun i y z => ?_) |> (LinearMap.congr_fun · q)
    exact ((k i y.2).map_smul (l i y.1 (v i z.1)) (x.1 i z.2)).symm.trans (congrArg _ (funext (by simp [vec, P, mul_comm])))
  have inj {s} (m : ∀ a, s a ∈ θ.span W) (z : R s = 0) : s = 0 := funext fun a => (θ.expand K (m a)).symm.trans <|
    sum_eq_zero fun j _ => (congrArg _ congr($z (d.cov j.2) a (c.cov j.1))).trans (map_zero _)
  have len {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] (f : M →ₗ[Λ] M') {T : Submodule Λ M} (h : ∀ s ∈ T, f s = 0 → s = 0) :
      rlen Λ T = rlen Λ (T.map f) := congrArg _ <| moduleLength_congr <| .ofBijective (f.submoduleMap T)
    ⟨(injective_iff_map_eq_zero _).2 fun s z => Subtype.ext (h _ s.2 congr(($z).1)), f.submoduleMap_surjective T⟩
  refine (len D fun s _ z => Tens.ext fun k => funext fun a => Tens.ext fun l => congr($z k a l)).trans <|
    .trans (relLength_eq (le_antisymm ?_ ?_)) (len R (T := .pi .univ (fun _ => θ.span F) ⊓ sliced L X Q (L.power E.word) N) fun s m => inj fun a => θ.span_mono sub (m.1 a trivial)).symm
  · rintro _ ⟨s, ⟨m, rel⟩, rfl⟩
    replace m := mem_sub.1 m
    obtain ⟨t, ht, z⟩ : D s ∈ (Submodule.pi .univ fun _ => θ.span W).map R := by
      obtain ⟨x, k, -, h⟩ := B.exists_coords (n := ⌈C⌉₊) fun i => Nat.cast_le.1 ((size i).trans (by push_cast; gcongr; exact Nat.le_ceil C))
      generalize hU : (Submodule.pi .univ fun _ => θ.span W).map R = U
      replace h := h V s (mem_part.2 fun l z => (congrArg (V.eval · s) (funext₂ fun i u => LinearMap.ext fun p => z i u p trivial : l = 0)).trans (evalHom s).map_zero)
      have (j : Fin ⌈C⌉₊) (a : α) : V.eval (k j) s a = ∑ i, Q.pure (toVec (c.mem i)) (evals L X Q (V.eval (k j) s a) (c.cov i)) := evals_injective L X Q <| by
        rw [map_sum]; exact ((action Q L.frame).expand c (le _ (m (k j)) a)).symm.trans (sum_congr rfl fun i _ => (evals_pure L X Q (toVec (c.mem i)) _).symm)
      refine Set.mem_of_eq_of_mem (s := U.comap D) h.symm (sum_mem fun j _ => ?_)
      refine Set.mem_of_eq_of_mem (s := (U.comap D).comap (V.pure (x j))) (univ_sum_single (V.eval (k j) s)).symm (sum_mem fun a _ => ?_)
      refine Set.mem_of_eq_of_mem (s := ((U.comap D).comap (V.pure (x j))).comap (.single Λ (fun _ => L.sec X Q) a)) (this j a) (sum_mem fun i _ => ?_)
      generalize evals L X Q (V.eval (k j) s a) (c.cov i) = q
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_comap, LinearMap.coe_single]
      rw [pure (c.mem i) (x j) a q, ← hU]
      exact Submodule.mem_map_of_mem (Submodule.le_comap_single_pi (fun _ => θ.span W) (i := a)
        (θ.pure_mem (E := W) (v := vec (c.vec i) (x j).1) (fun k u _ _ => Submodule.smul_mem _ _ (c.mem i k u.1)) q))
    refine ⟨t, ⟨fun a _ => ?_, (Submodule.mem_iInf _).2 fun k => Set.mem_of_eq_of_mem (s := N) congr($z k) (m k)⟩, z⟩
    refine θ.mem_of_rel K sub split (ht a trivial) fun m h => ?_
    let σ := finProdFinEquiv (m := n) (n := ⌈C⌉₊) |>.symm
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sum_apply] at rel
    exact (σ.sum_comp _).symm.trans <| .trans (sum_congr rfl fun j _ => congrArg _ congr($z (d.cov (σ j).2) a (c.cov (σ j).1))) <|
      rel a _ (m ∘ σ) (c.cov <| σ · |>.1) (d.cov <| σ · |>.2) fun i x f hf => .trans (σ.sum_comp fun j => ∑ b, m j i x b * K.cov j i b f) (h i x f ((eq i).le hf))
  · rintro _ ⟨t, ⟨m, sl⟩, rfl⟩
    obtain ⟨s, z⟩ : R t ∈ D.range := by
      rw [← univ_sum_single t, map_sum]
      refine sum_mem fun a _ => ?_
      rw [← θ.expand K (θ.span_mono sub (m a trivial)), ← LinearMap.coe_single Λ, map_sum, map_sum]
      exact sum_mem fun j _ => ⟨_, pure (c.mem j.1) ⟨d.vec j.2, fun _ _ => small_of_card _ size fun i p _ => (Submodule.mem_span_range_iff_exists_fun A).2 ⟨p, one i p⟩⟩ a _⟩
    refine ⟨s, ⟨mem_sub.2 fun k => Set.mem_of_eq_of_mem (s := N) congr($z k) ((Submodule.mem_iInf _).1 sl k), ?_⟩, z⟩
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sum_apply]
    exact fun a _ r l k h => (sum_congr rfl fun j _ => congrArg _ congr($z (k j) a (l j))).trans
      (θ.rel (m a trivial) r (fun j => cov (l j) (k j)) fun i x f hf => h i x f ((eq i).ge hf))

end GaussianVarieties.Fibre
