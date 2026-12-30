import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.GenericValues

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset TensorProduct GaussianCohomology GaussianFoundations.Laurent Local.Value
open Jets (rlen kos kos_apply)

attribute [local irreducible] Local.Value.eval Local.Value.pure Local.Value.map Local.Mod.tensAct Local.Value.sub Local.Value.part Local.Value.mark

variable {A Λ F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] {S : Blocks} [Nonempty S.ι] [OpField F] [Algebra Qbar F]
  [OpField R] [Algebra Qbar R] (X : Variety A) [e : Embedded X S] [Jets.Base X] (γ : Germs F R) {G : Local A} [Ring Λ] [BigLength Λ] {z : G.O} [Central z]

theorem defect_nonpos {σ M : Type} [Fintype σ] [LinearOrder σ] [AddCommGroup M] [Module Λ M] {x : σ → End Λ M} {N : ℤ → Submodule Λ M} [∀ g, FinLen Λ (N g)] {g}
    (h : letI C := Submodule.pi .univ fun U : Finset σ => N (g + #U); C ⊓ (kos x).ker ≤ C.map (kos x)) : defect x N g ≤ 0 := by
  rw [defect, rlen_eq_rlen_inf_ker_add_rlen_map _ (kos x)]; linarith [realLength_mono h]

theorem eventually_link : ∀ᶠ a in atTop, ∀ d ≥ a, ∀ n ≥ a, ∀ u : S.ι → ℕ, (∀ k, 0 < u k) →
    (∃ π : End A _, LinearMap.IsProj (thickDiagonalForms X u d n) π) ∧ finrank A (thickDiagonalForms X u d n) = finrank Qbar ((Ord.ofWord X [n]).baseChangeToQbar u d) :=
  (Fibre.eventually_sound X).mono fun a h d hd n hn u pos => by
    have := (‹Jets.Base X›).flat
    obtain ⟨F, π, eq, pr⟩ : (Ord.ofWord X [n]).Splits u d := one_smul ℕ u ▸ Ord.splits_of ((h u pos [n] (by simpa)).1 1 one_pos d (by omega)).1
    let g : X.A ⊗[A] X.A →ₗ[A] Index X u n × Unit → X.A := .pi fun p => evalSnd (dual X u n p.1)
    have inv : LeftInverse g (link X u n ()) := fun f => by ext; simp [g]
    have q : F.map (link X u n ()) = thickDiagonalForms X u d n := le_antisymm (Submodule.map_le_iff_le_comap.2 fun f m => ⟨Set.mem_of_eq_of_mem (link_apply ..)
      (sum_mem fun p _ => tmul_mem (by simpa using (eq.ge m).2 _) (basis X u n p).2), (Ord.mem_omega.1 (eq.ge m).1).2 ()⟩) fun y m =>
        have k : (∀ p, g y p ∈ X.deg (d • e.unit u)) ∧ link X u n () (g y) = y := tens₂_induction (P := fun y => (∀ p, g y p ∈ _) ∧ link X u n () (g y) = y) m.1 (by simp)
          (fun x m y k => ⟨fun _ => Submodule.smul_mem _ _ m, .trans (by simp [g, smul_tmul, tmul_sum]) (congrArg (x ⊗ₜ[A] ·) ((sum_dual X u n y).trans (X.O.proj_of_mem k)))⟩)
          fun _ _ a b => by simpa [a.2, b.2, -link_apply, -Prod.forall] using fun p => add_mem (a.1 p) (b.1 p)
        ⟨g y, eq.le ⟨⟨fun _ => trivial, fun _ => link_mem.1 (k.2.symm ▸ m.2)⟩, fun p => by simpa using k.1 p⟩, k.2⟩
    have : Module.Finite A F := .of_fg ((Submodule.fg_pi fun _ => X.fg_deg _).of_le fun f m j _ => (eq.ge m).2 j)
    have same (F : Submodule A _) := (F.equivMapOfInjective _ inv.injective).finrank_eq.symm
    rw [Ord.baseChangeToQbar_eq eq, LinearEquiv.finrank_map_eq, finrank_baseChange_eq, ← q]
    exact ⟨⟨link X u n () ∘ₗ π ∘ₗ g, fun _ => ⟨_, pr.1 _, rfl⟩, by rintro _ ⟨f, m, rfl⟩; exact congrArg (link X u n ()) ((congrArg π (inv f)).trans (pr.2 f m))⟩,
      (same F :)⟩

namespace Layout
variable (L : Layout S G) {Q : G.Value Λ} {N : Submodule Λ Q}

theorem thick_eq (d n : ℕ) (i) : L.thick X d n i = thickDiagonalForms X (L.u i) d n := by rw [thick, forms₂, degree_nat, degree_nat]

variable (Q N) in
abbrev pairs (a c : ℚ) : Submodule Λ (L.square.sec (X.prod X) Q) := Q.sub _ _ _ N ⊓ Q.part _ _ fun i => SetLike.coe (L.thick X a c i)

variable {X L}

theorem Agrees.eq_zero {t : L.square.sec (X.prod X) Q} {a c} (h : Agrees Q 0 t) (m : t ∈ Q.part _ _ fun i => SetLike.coe (L.thick X a c i)) : t = 0 := Tens.ext fun l =>
  (Local.Value.mem_sub.1 (exists_agrees whole_bot (thick_le m) fun l l' => (h l l').symm.trans (by rw [map_zero]; exact map_zero _)).1 l).trans (map_zero _).symm

theorem mem_thickened (w : Q.Whole N) {a c s} : s ∈ (L.thickened Λ X z).sub Q N a c ↔ ∃ t ∈ L.pairs X Q N a c, Agrees Q (s ()) t :=
  ⟨fun h => have ⟨k, t, m, r⟩ := h () trivial; ⟨t, ⟨(exists_agrees w (thick_le m) fun l l' => r l l' ▸ Local.Value.mem_sub.1 (Local.Value.mem_sub.1 k.1 l').1 l).1, m⟩, r⟩,
    fun ⟨t, m, r⟩ _ _ => ⟨mem_top w ⟨t, m.2, r⟩ fun l l' => r l l' ▸ Local.Value.mem_sub.1 m.1 _, t, m.2, r⟩⟩

theorem Agrees.axis {s t} (h : Agrees Q s t) (j) : Agrees Q (L.axis₂ X Q L X ((S.prod S).axis j) s) (L.square.axes (X.prod X) _ j t) := fun l l' => by
  obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro (S.axis_surjective ((S.prod S).axis j <| .inl ·)) (S.axis_surjective ((S.prod S).axis j <| .inr ·))
  rw [axis₂, ← hp, ← hq]
  refine (congrArg _ ((((L.has_axis' X p).linear (L.sec X Q)).hom.eval ..).trans (congrArg _ ((L.sec X Q).toValue.eval_smul (L.has_axis' X q) l' s)))).trans
    ((Q.eval_smul (L.has_axis' X p) ..).trans ((h _ _).trans (.trans ?_ (Q.eval_smul (L.square.has_axis' (X.prod X) j) ..).symm)))
  have k i : (Embedded.axes (X := X.prod X) inferInstance (L.square.u i)).val j = (e.axes (L.u i)).val p ⊗ₜ (e.axes (L.u i)).val q := by
    rw [← mul_one ((e.axes _).val p), ← one_mul ((e.axes _).val q), ← Algebra.TensorProduct.tmul_mul_tmul]
    refine .trans (congrArg (e.prodReduce e) ?_) ((map_mul ..).trans (congrArg₂ _ (e.prodReduce_inl e _) (e.prodReduce_inr e _)))
    simp [Blocks.axes, hp, hq]; rfl
  refine congrArg (Q.eval · _) (funext₂ fun i u => ?_)
  rw [k]; exact TensorProduct.ext' fun _ _ => congrArg (box l l' i u) (Algebra.TensorProduct.tmul_mul_tmul ..).symm

variable (X)

theorem eventually_steady : ∀ᶠ a in atTop, ∀ d ≥ a, ∀ n ≥ a, ∀ {G : Local A} (L : Layout S G) (z : G.O) [Central z] {Λ : Type} [Ring Λ] [BigLength Λ] {Q : G.Value Λ} {N}, Q.Fine z N →
    defect (fun j => (L.axis₂ X Q L X ((S.prod S).axis j)).compLeft Unit) (fun g => (L.thickened Λ X z).sub Q N ((d : ℕ) + g) ((n : ℕ) + g : ℤ)) 0 ≤ 0 ∧
    ∀ {r}, Tendsto (fun i => finrank Qbar ((Ord.ofWord X [n]).baseChangeToQbar (L.u i) d) / S.vol (L.u i ·) ^ 2) G.filter (𝓝 r) → rlen Λ ((L.thickened Λ X z).sub Q N d n) = r * rlen Λ N := by
  obtain ⟨c, good⟩ := Jets.exists_thick X
  have := (inferInstance : Jets.Base (X.prod X)).flat
  filter_upwards [eventually_link X, eventually_all.2 (eventually_gt_atTop <| c ·)] with a link room d hd n hn G L z _ Λ _ _ Q N f
  have pc (k : ℕ) := L.square.isPiece_of (X.prod X) (F := L.thick X (d + k : ℕ) (n + k : ℕ)) (Bounds.mono _ (L.adm_square X (Fibre.adm_forms L X _) (Fibre.adm_forms L X _))
    fun _ => inf_le_left) fun i => L.thick_eq X _ _ i ▸ (link _ (by omega) _ (by omega) _ (L.pos i)).1
  refine ⟨?_, fun lim => ?_⟩; swap
  · obtain ⟨β, B, -⟩ := pc 0
    refine .trans (rlen_eq_of_injective_of_image_eq (N' := L.pairs X Q N d n) (.pi fun l : _ × _ => Q.eval l.1 ∘ₗ (L.sec X Q).eval l.2 ∘ₗ .proj (φ := fun _ => L.sec₂ X Q L X) ())
      (.pi fun l : _ × _ => Q.eval (box l.1 l.2))
      (fun s _ z => funext fun _ => Agrees.unique (t := 0) (fun l l' => (congrFun z (l, l')).trans (map_zero _).symm) .zero)
      (fun t m z => Agrees.eq_zero (fun l l' => (Agrees.zero l l').trans ((map_zero _).trans (congrFun z (l, l')).symm)) m.2)
      (fun s m => ((mem_thickened f.whole).1 m).imp fun _ h => ⟨h.1, funext fun _ => (h.2 _ _).symm⟩) fun t m => ?_)
      (have := f.fin; B.finLen f.whole.stable (lim.congr fun i => ?_) L.square.card_pos).2
    · obtain ⟨-, s, -, r⟩ := exists_agrees f.whole (thick_le m.2) fun _ _ => Local.Value.mem_sub.1 m.1 _
      exact ⟨fun _ => s, (mem_thickened f.whole).2 ⟨t, m, r⟩, funext fun _ => r _ _⟩
    · rw [← B.finrank_eq, thick_eq, ← (link d hd n hn _ (L.pos i)).2, sq, ← L.card]; exact congrArg _ (mod_cast (Fintype.card_prod ..).symm)
  have mul i (U : Finset _) j (m : j ∈ U) p (k : p ∈ L.thick X (d + #(U.erase j) : ℕ) (n + #(U.erase j) : ℕ) i) :
      (Embedded.axes (X := X.prod X) inferInstance (L.square.u i)).val j * p ∈ L.thick X (d + #U : ℕ) (n + #U : ℕ) i := by
    rw [thick_eq] at k ⊢
    exact ⟨(X.prod X).mul_mem (g := (e.unit (L.u i), e.unit (L.u i))) ((Embedded.axes (X := X.prod X) inferInstance (L.square.u i)).mem j) k.1
      (by rw [← card_erase_add_one m]; exact Prod.ext (succ_nsmul' ..).symm (succ_nsmul' ..).symm), Ideal.mul_mem_left _ _ k.2⟩
  have ex := exists_kos_eq (P := fun _ => (X.prod X).A) (T := (X.prod X).A) (Q := Q) (N := N) (x := fun i => (Embedded.axes (X := X.prod X) inferInstance (L.square.u i)).val) (pc <| #·)
    (L.square.has_axis' (X.prod X)) mul (fun i x m z => ?_) f.whole.stable
  swap
  · have g (k : ℕ) : (((d + k) • e.unit (L.u i), (n + k) • e.unit (L.u i)) : (X.prod X).G) = _ + k • (Embedded.axes (X := X.prod X) inferInstance (L.square.u i)).deg :=
      show _ = ((d • e.unit (L.u i), n • e.unit (L.u i)) : _ × _) + k • (e.unit (L.u i), e.unit (L.u i)) by simp [add_smul]
    simp only [thick_eq, thickDiagonalForms, g] at m ⊢
    obtain ⟨y, k, q⟩ := Fibre.exists_koszul (M := (X.prod X).O.sub (e.thick (L.u i))) (Embedded.axes (X := X.prod X) inferInstance (L.square.u i)) (c := fun U => ⟨x U, (m U).2⟩) (fun k => by
      have up b (l : a ≤ b) := exists_add_of_le (show c + L.u i ≤ (b + k) • L.u i from fun j => by have := room j; have := L.pos i j; simp; nlinarith)
      obtain ⟨⟨v, p⟩, w, q⟩ := And.intro (up d hd) (up n hn)
      rw [← g, ← e.unit_times, ← e.unit_times, p, q, e.unit_plus _ v, e.unit_plus _ w]; exact (good _).1 (Sum.elim v w)) (m · |>.1)
      (funext fun U => Subtype.ext (.trans (Submodule.coe_sum ..) (congrFun z U)))
    exact ⟨(y · |>.1), fun U => ⟨k U, (y U).2⟩, funext fun U => ((congrArg Subtype.val (congrFun q U)).symm.trans (Submodule.coe_sum ..)).symm⟩
  have k {s : _ → Unit → _} {t : Finset _ → _} (h : ∀ U, Agrees Q (s U ()) (t U)) U :
      Agrees Q (kos (fun j => (L.axis₂ X Q L X ((S.prod S).axis j)).compLeft Unit) s U ()) (kos (L.square.axes (X.prod X) _) t U) := by
    rw [kos_apply, kos_apply, Finset.sum_apply]
    exact sum_hom_rel .zero fun j _ _ => .add fun l l' => ((congrArg _ (map_zsmul ..)).trans (map_zsmul ..)).trans ((congrArg _ ((h _).axis j l l')).trans (map_zsmul ..).symm)
  have := fun a => ((L.thickened Λ X z).graded f a).fin
  refine defect_nonpos fun s ⟨m, (z : _ = _)⟩ => ?_
  simp only [zero_add] at m ⊢
  choose t h using fun U => (mem_thickened f.whole).1 (m U trivial)
  obtain ⟨y, m, rfl⟩ := @ex t ⟨fun U _ => (h U).1, funext fun U => Agrees.eq_zero (a := (d + #U : ℕ)) (c := (n + #U : ℕ)) (by have := k (h · |>.2) U; rwa [z] at this) <| by
    rw [kos_apply]; exact sum_mem fun j m => zsmul_mem (mem_part.2 fun l z => (Q.eval_smul (L.square.has_axis' (X.prod X) j) ..).trans
      (mem_part.1 (h (U.erase j)).1.2 _ fun i u p k => z i u _ (mul i U j m p k))) _⟩
  choose x _ r using fun U => (exists_agrees f.whole (thick_le (m U trivial).2) fun _ _ => Local.Value.mem_sub.1 (m U trivial).1 _).2
  exact ⟨fun U _ => x U, fun U n => (mem_thickened f.whole).2 ⟨_, m U n, r U⟩, funext₂ fun U _ => (k (s := fun U _ => x U) r U).unique (h U).2⟩

theorem eventually_le [Transfer.Rational A] : ∀ᶠ a : ℕ in atTop, ∀ d ≥ a, ∀ n ≥ a, ∀ {G : Local A} (L : Layout S G) (z : G.O) [Central z] {Λ : Type} [Ring Λ] [BigLength Λ] (Q : G.Value Λ) N,
    ∀ T ⊆ .range spot, (L.thickened Λ X z).sub Q N d n ≤ L.sol₂ X Q N L X (ofMarks _ T) d n := (eventually_link X).mono fun a link d hd n hn G L z _ Λ _ _ Q N T sub s m => by
  obtain ⟨top, t, m, r⟩ := m () trivial
  refine mem_sol.2 ⟨fun _ => top, Set.forall_mem_image.2 fun c k => mem_mark.2 fun _ ω' l' z' => mem_mark.2 fun _ ω l z => ?_⟩
  obtain ⟨p, rfl⟩ := sub k
  have pc := L.square.isPiece_of (X.prod X) (F := L.thick X d n) (Bounds.mono _ (L.adm_square X (Fibre.adm_forms L X _) (Fibre.adm_forms L X _))
    fun _ => inf_le_left) fun i => L.thick_eq X _ _ i ▸ (link d hd n hn _ (L.pos i)).1
  refine Eq.trans ?_ (pc.sum_eq_zero m (fun j : _ × _ => ω j.1 * ω' j.2) (fun j => box (l j.1) (l' j.2)) (.of_forall fun i u f m => ?_))
  · rw [Fintype.sum_prod_type]; refine sum_congr rfl fun j _ => ((congrArg _ (map_sum ..)).trans (map_sum ..)).trans (sum_congr rfl fun k _ => ?_)
    rw [map_mul, ← r]; exact congrArg (Q.scalar (ω j)) ((eval_op ..).trans (by rw [form_apply]; simp [scalar]))
  obtain ⟨ev, tm, mem⟩ := exists_evalBar X X
  obtain ⟨q, eq⟩ := spot_turn L.conj p
  refine .trans ?_ (z' i u.2 _ ((mem (L.u i) (L.u i) (p.mark.turn L.conj) ((p.dual 1).turn L.conj) (1 ⊗ₜ f)).1
    ((congrArg (baseChangeToQbar (X.prod X) (Sum.elim (L.u i) (L.u i))) (eq.symm.trans (c := join _ _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))).le
      (mem_spot X _ m.2 q)) (∑ j, ω j • (l j i u.1).baseChange Qbar) fun x m => by simpa using z i u.1 x m))
  clear m; induction f using TensorProduct.inductionOn with
  | add x y a b => exact .trans (by simp only [← sum_add_distrib, ← mul_add, ← map_add]) ((congrArg₂ (· + ·) a b).trans (by simp only [← sum_add_distrib, ← mul_add, ← map_add, ← tmul_add]))
  | tmul x y =>
    rw [tm, Fintype.sum_prod_type_right]
    have q j k : box (l j) (l' k) i u (x ⊗ₜ y) = l' k i u.2 y * l j i u.1 x := dualDistrib_apply .. |>.trans (mul_comm ..)
    simp only [q]; simp [mul_sum, sum_mul, Algebra.smul_def (R := A), mul_comm, mul_left_comm, mul_assoc]

end Layout

variable (mov : ∀ k, S.moving k)
include mov

theorem isCycle_spots : γ.IsCycle (ofMarks F (.range (spot (S := S)))) := by
  letI Y := S.var Qbar
  obtain ⟨c, good⟩ := Jets.exists_thick Y
  obtain ⟨a, near, room⟩ := ((eventually_formsIn Y).and (eventually_all.2 (eventually_gt_atTop <| c ·))).exists
  have un n : (S.prod S).units n = Sum.elim (fun _ => n) fun _ => (n : ℕ) := by ext (k | k) <;> exact if_pos (mov k)
  have sub : ∀ m ∈ Set.range spot, ∀ᶠ i in γ.filter, (S.embedded Qbar).thick (fun _ => γ.n i) ≤ (m.ideal ((S.prod S).units (γ.n i))).map (Embedded.reduce (X := Y.prod Y)) :=
    Set.forall_mem_range.2 fun p => .of_forall fun i => by rw [un, ideal_spot]; simpa using Jets.thick_le_pairIdeal (X := Y) 1 (fun _ => γ.n i) p
  have deg {x : (S.prod S).ι → ℝ} (l : ∀ k, a ≤ x k) (n : ℕ) : (∀ k, a * n ≤ ⌈x k * n⌉₊) ∧
      (fun k => ⌈x k * ((S.prod S).units n k : ℕ)⌉) = Sum.elim (fun k => (⌈x (.inl k) * n⌉₊ : ℤ)) fun k => ⌈x (.inr k) * n⌉₊ :=
    ⟨fun k => Nat.cast_le.1 (.trans (by grw [← l k]; simp) (Nat.le_ceil _)), by
      rw [un]; ext (k | k) <;> exact (Int.natCast_ceil_eq_ceil (mul_nonneg (a.cast_nonneg.trans (l _)) n.cast_nonneg)).symm⟩
  refine Class.CutsOut.isCycle ⟨sub, (eventually_ge_atTop fun _ => (a : ℝ)).mono fun x l => Class.CutsOut.tendsto_of_le sub fun ε p => ?_,
    (eventually_ge_atTop fun _ => (a : ℝ)).mono fun x l i => ?_⟩
  · obtain ⟨b, le⟩ := (eventually_all.2 (tendsto_natCast_atTop_atTop.eventually_ge_atTop <| x ·)).exists
    obtain ⟨s, h⟩ := near b ε p
    refine ⟨spot '' s, Set.image_subset_range .., Set.toFinite _, .of_forall fun i => ?_⟩
    have up k : ⌈x k * γ.n i⌉₊ ≤ b * γ.n i := Nat.ceil_le.2 (by grw [le k]; simp)
    have v := pow_pos (Fibre.vol_pos (S := S) fun _ => γ.pos i) 2
    rw [Class.share, Class.share, (deg l _).2, un, show (S.prod S).volAt (γ.n i) = (S.vol fun _ => γ.n i) ^ 2 from
      (Fintype.prod_sum_type _).trans (by simp [Blocks.units, mov, sq, Blocks.vol]), div_add' _ _ _ v.ne']
    exact div_le_div_of_nonneg_right (h _ (fun _ => γ.pos i) _ ⟨fun _ => (deg l _).1 _, fun _ => up _⟩ _ ⟨fun _ => (deg l _).1 _, fun _ => up _⟩) v.le
  have up (f : S.ι → (S.prod S).ι) := exists_add_of_le (show c + (fun _ => γ.n i) ≤ fun k => ⌈x (f k) * γ.n i⌉₊ from
    fun j => .trans (by have := room j; have := γ.pos i; simp; nlinarith) ((deg l _).1 _))
  obtain ⟨⟨v, p⟩, w, q⟩ := And.intro (up .inl) (up .inr)
  rw [(deg l _).2]
  change Variety.Mod.Good (X := Y.prod Y) _ ((S.embedded Qbar).unit fun k => ⌈x (.inl k) * γ.n i⌉₊, (S.embedded Qbar).unit fun k => ⌈x (.inr k) * γ.n i⌉₊)
  rw [p, q, Embedded.unit_plus _ _ v, Embedded.unit_plus _ _ w]; exact (good _).1 (Sum.elim v w)

end GaussianVarieties.Contract
