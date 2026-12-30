import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.FormsOnPowers

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
noncomputable section
namespace GaussianVarieties.Contract.Layout
open Filter Module RamanujanBound Function Finset TensorProduct Local Local.Value
open Jets (rlen kos kos_apply)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ J J' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks} [Fintype J] [Fintype J']
  (X : Variety A) [e : Embedded X S] [base : Jets.Base X] (L : Layout S G)

theorem lTensor_mem {B T U : Type} [Ring B] [Algebra A B] [Ring T] [Algebra A T] [Ring U] [Algebra A U] {H : Submodule A B} {K K'} {f : T →ₗ[A] U} {x} (m : x ∈ tens₂ H K)
    (h : ∀ t ∈ K, f t ∈ K') : f.lTensor B x ∈ tens₂ H K' := (Submodule.map₂_le (r := (tens₂ H K').comap (f.lTensor B))).2 (fun _ m t n => tmul_mem m (h t n)) m

theorem isPiece_of {F} (a : (e.bounds L.u).Adm F) (h : ∀ i, ∃ π : End A _, LinearMap.IsProj (F i) π) : IsPiece L.frame (e.bounds L.u) fun i => (F i : Set X.A) := by
  choose π h using h
  have := base.flat
  have ⟨g, D, l, k⟩ := a
  have fin i : Module.Finite A (F i) := .of_fg ((X.fg_deg _).of_le (k i))
  obtain ⟨C, b⟩ := Jets.exists_basis X D
  choose β b l using fun i => b _ (L.pos i) _ (l i)
  exact ⟨fun i => .of (Fin (finrank A (F i))), .of (fun _ => finBasis ..) (h · |>.codRestrict) (by simp) fun _ k => L.small X (Bounds.mul _ k a)
    fun i _ ⟨_, m, j, q⟩ => q ▸ Submodule.mul_mem_mul m (finBasis A (F i) j).2, C, fun i => by
      grw [L.card, ← l, ← finrank_eq_card_basis (b i), ← Submodule.finrank_mono (k i)]; exact Nat.cast_le.2 (Fintype.card_fin _).le⟩

abbrev square : Layout (S.prod S) G where
  u i := Sum.elim (L.u i) (L.u i)
  pos i := Sum.rec (L.pos i) (L.pos i)
  conj := Sum.elim L.conj L.conj
  frame := L.frame.mul L.frame
  card i := .trans (by rw [Fintype.card_prod, Nat.cast_mul, L.card]; rfl) (Fintype.prod_sum_type _).symm

abbrev forms₂ (a c : ℚ) (i : G.I) : Submodule A (X.prod X).A := (X.prod X).deg (e.degree fun k => ⌈a * L.u i k⌉, e.degree fun k => ⌈c * L.u i k⌉)
abbrev thick (a c : ℚ) (i : G.I) : Submodule A (X.prod X).A := L.forms₂ X a c i ⊓ (e.thick (L.u i)).restrictScalars A

theorem adm_square {H K} : (e.bounds L.u).Adm H → (e.bounds L.u).Adm K → (Embedded.bounds (X := X.prod X) inferInstance L.square.u).Adm fun i => tens₂ (H i) (K i)
  | ⟨g, C, a, h⟩, ⟨g', D, b, k⟩ => ⟨fun i => Sum.elim (g i) (g' i), C + D, fun i => Sum.rec (fun k => (a i k).trans (by dsimp; gcongr; simp)) fun k => (b i k).trans (by dsimp; gcongr; simp),
    fun i => Submodule.map₂_le_map₂ (h i) (k i)⟩

variable {X L} {Q : G.Value Λ} {N : Submodule Λ Q} {a c : ℚ} {s s' : L.sec₂ X Q L X} {t t' : L.square.sec (X.prod X) Q}

def box (l l' : Cov (fun _ => X.A) L.frame) : Cov (fun _ => (X.prod X).A) L.square.frame := fun i u => dualDistrib A X.A X.A (l i u.1 ⊗ₜ l' i u.2)

def boxes (x : Fibre.Coords J L.frame.w (Fibre.forms L X a)) (y : Fibre.Coords J' L.frame.w (Fibre.forms L X c)) : Fibre.Coords (J × J') L.square.frame.w (L.forms₂ X a c) :=
  ⟨fun j i u => x.vec j.1 i u.1 ⊗ₜ y.vec j.2 i u.2, fun j => box (x.cov j.1) (y.cov j.2), fun _ _ _ => tmul_mem (x.mem _ _ _) (y.mem _ _ _), fun i _ m =>
    tens₂_induction (P := fun f => ∑ j : _ × _, ∑ u : _ × _, dualDistrib A _ _ (x.cov j.1 i u.1 ⊗ₜ y.cov j.2 i u.2) f • x.vec j.1 i u.1 ⊗ₜ[A] y.vec j.2 i u.2 = f) m (by simp)
      (fun f m g n => by
        conv_rhs => rw [← x.sum i f m, ← y.sum i g n, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', sum_tmul]
        simp only [tmul_sum, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (.prodProdProdComm ..) _ _ fun _ => by simp [smul_tmul', smul_smul, mul_comm]) fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b]⟩

section
variable (X L a c)

theorem degree_nat (n : ℕ) (i) : (e.degree fun k => ⌈(n * L.u i k : ℚ)⌉) = n • e.unit (L.u i) := by simpa using L.degree_int X n i

theorem isPiece_square : IsPiece L.square.frame (Embedded.bounds (X := X.prod X) inferInstance L.square.u) fun i => SetLike.coe (L.forms₂ X a c i) :=
  L.square.isPiece_of (X.prod X) (L.adm_square X (Fibre.adm_forms ..) (Fibre.adm_forms ..)) fun _ => ⟨(X.prod X).O.proj _, (X.prod X).O.proj_mem _, fun _ => (X.prod X).O.proj_of_mem⟩

theorem exists_square : ∃ (m n : ℕ) (x : Fibre.Coords (Fin m × Fin n) L.square.frame.w (L.forms₂ X a c)), ∀ j, ∃ l l', x.cov j = box l l' :=
  have ⟨_, ⟨x⟩⟩ := (L.isPiece X a).coords; have ⟨_, ⟨y⟩⟩ := (L.isPiece X c).coords; ⟨_, _, boxes x y, fun _ => ⟨_, _, rfl⟩⟩

end

abbrev IsBox (v v' : Vec (fun _ => X.A) L.frame (e.bounds L.u)) (V : Vec (fun _ => (X.prod X).A) L.square.frame (Embedded.bounds (X := X.prod X) inferInstance L.square.u)) : Prop :=
  V.1 = fun i u => (v.1 i u.1 ⊗ₜ v'.1 i u.2 : X.A ⊗[A] X.A)

variable (Q s t) in
def Agrees : Prop := ∀ l l', Q.eval l ((L.sec X Q).eval l' s) = Q.eval (box l l') t

theorem Agrees.zero : Agrees (L := L) (X := X) Q 0 0 := fun _ _ => by simp only [map_zero]
theorem Agrees.add (h : Agrees Q s t) (k : Agrees Q s' t') : Agrees Q (s + s') (t + t') := fun l l' => by simp only [map_add, h l l', k l l']
theorem Agrees.unique (h : Agrees Q s t) (k : Agrees Q s' t) : s = s' := Tens.ext fun _ => Tens.ext fun _ => (h ..).trans (k ..).symm

theorem Agrees.pure {v v' V} (h : IsBox (L := L) (X := X) v v' V) (q) : Agrees Q ((L.sec X Q).pure v' (Q.pure v q)) (Q.pure V q) := fun l l' =>
  ((congrArg _ (eval_pure ..)).trans (eval_op ..)).trans <| by
    rw [eval_pure, eval_pure, ← End.mul_apply, ← map_mul, ← G.mat_kronecker, h]; exact congrArg (fun m => Q.op (G.mat _ m) q) (funext₃ fun _ _ _ => (dualDistrib_apply ..).symm)

@[elab_as_elim] theorem square_induction {P : L.square.sec (X.prod X) Q → Prop} (m : t ∈ Q.part _ _ (L.forms₂ X a c ·)) (zero : P 0) (add : ∀ s t, P s → P t → P (s + t))
    (pure : ∀ (v v' : Vec _ L.frame (e.bounds L.u)) V l l', (∀ i u, v.1 i u ∈ Fibre.forms L X a i ∧ v'.1 i u ∈ Fibre.forms L X c i) →
      IsBox v v' V → P (Q.pure V (Q.eval (box l l') t))) : P t := by
  obtain ⟨⟨_, ⟨x⟩⟩, _, ⟨y⟩⟩ := And.intro (L.isPiece X a).coords (L.isPiece X c).coords
  obtain ⟨v, hv, -⟩ := sum_pure_eval (Λ := Λ) (L.isPiece X a) x
  obtain ⟨w, hw, -⟩ := sum_pure_eval (Λ := Λ) (L.isPiece X c) y
  obtain ⟨V, hV, sum⟩ := sum_pure_eval (Λ := Λ) (L.isPiece_square X a c) (boxes x y)
  exact sum Q t m ▸ sum_induction _ P add zero fun j _ => pure (v j.1) (w j.2) _ (x.cov j.1) (y.cov j.2) (fun _ _ => by rw [hv, hw]; exact ⟨x.mem _ _ _, y.mem _ _ _⟩) (by rw [IsBox, hV, hv, hw]; rfl)

theorem exists_agrees (w : Q.Whole N) (m : t ∈ Q.part _ _ (L.forms₂ X a c ·)) (n : ∀ l l', Q.eval (box l l') t ∈ N) :
    t ∈ Q.sub _ _ _ N ∧ ∃ s ∈ L.top X (L.sec X Q).toValue (L.top X Q N a) c, Agrees Q s t :=
  square_induction (P := fun t => t ∈ Q.sub _ _ _ N ∧ ∃ s ∈ L.top X (L.sec X Q).toValue (L.top X Q N a) c, Agrees Q s t) m ⟨zero_mem _, 0, zero_mem _, .zero⟩
    (fun _ _ ⟨a, _, b, c⟩ ⟨d, _, e, f⟩ => ⟨add_mem a d, _, add_mem b e, c.add f⟩) fun _ _ _ l l' m q => ⟨(pure_mem (E := fun _ => .univ) w.stable (n l l') (by simp)).1, _,
      pure_mem (whole_top w a).stable (pure_mem w.stable (n l l') fun i u => Submodule.subset_span (m i u).1) fun i u => Submodule.subset_span (m i u).2, .pure q _⟩

theorem Agrees.map (h : Agrees Q s t) (m : t ∈ Q.part _ _ (L.forms₂ X a c ·)) {f g : End Λ _}
    (k : ∀ v v' V q, IsBox v v' V → Agrees Q (f ((L.sec X Q).pure v' (Q.pure v q))) (g (Q.pure V q))) : Agrees Q (f s) (g t) :=
  have ⟨_, a, b⟩ := square_induction (P := fun t => ∃ s, Agrees Q s t ∧ Agrees Q (f s) (g t)) m ⟨0, .zero, by rw [map_zero, map_zero]; exact .zero⟩
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, by rw [map_add, map_add]; exact b.add d⟩) fun _ _ _ _ _ _ q => ⟨_, .pure q _, k _ _ _ _ q⟩
  a.unique h ▸ b

theorem Agrees.right (h : Agrees Q s t) (m : t ∈ Q.part _ _ (L.forms₂ X a c ·)) {𝔣 : G.Frame} [G.Has 𝔣] {H x} (ad : (e.bounds L.u).Adm H) (k : Entries H x) :
    Agrees Q ((L.sec₂ X Q L X).act (𝔣.ker x) s) ((L.square.sec (X.prod X) Q).act (𝔣.ker fun i => (x i).map (X.snd X).ring) t) := h.map m fun v v' V q eq l l' => by
  have k' : Entries (B := fun _ => (X.prod X).A) (fun i => tens₂ 1 (H i)) fun i => (x i).map (X.snd X).ring := fun i _ _ => tmul_mem one_mem_one (k i _ _)
  rw [sec_ker, sec_ker]
  refine ((congrArg _ ((L.sec X Q).toValue.toMod.eval_act ((Bounds.right ..).adm ad) (k.map _) ..)).trans (eval_op ..)).trans
    (.trans ?_ (Q.toMod.eval_act ((Bounds.right ..).adm (L.adm_square X (Bounds.one _) ad)) (k'.map _) ..).symm)
  rw [eval_pure, ← End.mul_apply, ← map_mul]
  refine congrArg (Q.op · q) ((G.mat_kronecker L.frame (L.frame.mul 𝔣) ..).symm.trans (congrArg G.act (Frame.ker_congr (fun _ _ => rfl) fun i y z => ?_)))
  simp only [Contract.coefs, eq]
  have (l l' : Dual A X.A) (x v v' : X.A) : l v * (l' (x * v') * 1) = dualDistrib A _ _ (l ⊗ₜ l') (1 ⊗ₜ x * v ⊗ₜ v') * 1 := by simp
  exact this ..

theorem Agrees.left {B : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] {𝓑 : Bounds A B} {M : G.Mod Λ 𝓑} {s t} (h : Agrees M.toValue s t)
    (m : t ∈ M.part _ _ (L.forms₂ X a c ·)) {H K x} (ad : 𝓑.Adm H) (ad' : (e.bounds L.u).Adm K) (k : ∀ i, x i ∈ tens₂ (H i) (K i)) :
    Agrees M.toValue ((L.sec X M.toValue).map _ _ _ (L.sec X M.toValue).toValue ((M.tens (fun _ => X.A) L.frame (e.bounds L.u)).smul x) s)
      ((M.tens (fun _ => (X.prod X).A) _ _).smul (fun i => (X.fst X).alg.toLinearMap.lTensor _ (x i)) t) := h.map m fun v v' V q eq l l' => by
  have has : (𝓑.tens (e.bounds L.u)).Has x := ⟨_, Bounds.adm_tens ad ad', k⟩
  refine (congrArg _ (((has.linear (M.tens _ _ _)).hom.eval ..).trans (congrArg _ ((eval_pure ..).trans (op_pure ..))))).trans ((M.eval_smul_shift has L.frame ..).trans
    (.trans ?_ (M.eval_act (Bounds.adm_tens ad (L.adm_square X ad' (Bounds.one _))) (.diagonal fun i => lTensor_mem (k i) fun _ m => tmul_mem m one_mem_one) ..).symm))
  refine congrArg (M.act · q) (Frame.ker_congr (fun _ _ => rfl) fun i y z => ?_)
  change coef _ _ (x i) * _ = coef _ (V.1 i _) (LinearMap.lTensor _ _ (x i))
  rw [eq]
  induction x i with
  | add _ _ a b => simp only [map_add, add_mul, a, b]
  | tmul y z =>
    rw [← Algebra.commutes, ← Algebra.smul_def, coef_tmul, smul_smul]
    have (l l' : Dual A X.A) (v v' : X.A) : l' v' * l (z * v) = dualDistrib A _ _ (l ⊗ₜ l') (z ⊗ₜ 1 * v ⊗ₜ v') := by simp [mul_comm]
    exact congrArg (· • y) (this ..)

theorem thick_le (m : t ∈ Q.part _ _ (L.thick X a c ·)) : t ∈ Q.part _ _ (L.forms₂ X a c ·) := mem_part.2 fun l z => mem_part.1 m l fun i u f m => z i u f m.1

theorem mul_mem_thick {a' c' i x y} (m : x ∈ tens₂ (L.between X a a' i) (L.between X c c' i)) (n : y ∈ L.thick X a c i) : (show (X.prod X).A from x) * y ∈ L.thick X a' c' i :=
  ⟨(X.prod X).mul_mem (g := (_, _)) m n.1 (by refine Prod.ext ?_ ?_ <;> exact (map_add ..).symm.trans (congrArg e.degree (by ext; simp))), Ideal.mul_mem_left _ _ n.2⟩

theorem one_mem_between (c i) : 1 ∈ L.between X c c i := by simpa [between, ← Pi.zero_def] using X.one_mem

variable (X L Q N a c) in
def ideal : Submodule Λ (L.sec₂ X Q L X) where
  carrier := {s | ∃ t ∈ Q.part _ _ (L.thick X a c ·), Agrees Q s t}
  zero_mem' := ⟨0, zero_mem _, .zero⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, b.add d⟩
  smul_mem' := fun r _ ⟨_, a, b⟩ => ⟨_, Submodule.smul_mem _ r a, fun l l' => by simp only [map_smul, b l l']⟩

theorem mem_top (w : Q.Whole N) (h : s ∈ L.ideal X Q a c) (n : ∀ l l', Q.eval l ((L.sec X Q).eval l' s) ∈ N) : s ∈ L.top X (L.sec X Q).toValue (L.top X Q N a) c :=
  have ⟨_, m, r⟩ := h; have ⟨_, _, k, q⟩ := exists_agrees w (thick_le m) fun l l' => r l l' ▸ n l l'; q.unique r ▸ k

variable [Nonempty S.ι]

theorem mem_ideal {a : ℤ} (h : s ∈ ⨆ a : ℤ, L.ideal X Q a c) (m : s ∈ L.top X (L.sec X Q).toValue (L.top X Q N a) c) : s ∈ L.ideal X Q a c := by
  have k {N s} {b : ℤ} (m : s ∈ L.top X Q N b) (l : Cov (fun _ => X.A) L.frame) : Q.eval (fun i u => l i u ∘ₗ X.O.proj (a • e.unit (L.u i))) s = evalHom s (if b = a then l else 0) :=
    sub_eq_zero.1 <| ((evalHom s).map_sub ..).symm.trans <| mem_part.1 m.2 _ fun i u f n => sub_eq_zero.2 <| (congrArg (l i u) (X.O.proj_eq_ite n _)).trans <| by
      have : b • e.unit (L.u i) = a • e.unit (L.u i) ↔ b = a := ⟨fun q => by
        simpa [Embedded.unit, (L.pos i _).ne'] using congrArg (e.degree.symm · (Classical.arbitrary _)) q, congrArg (· • _)⟩
      rw [degree_int]; by_cases q : b = a <;> simp [this, q]
  refine Exists.imp (fun t => And.imp_right fun h l l' => ((k (Value.mem_sub.1 m.1 l') l).trans (by rw [if_pos rfl]; rfl)).symm.trans (h l l')) <| Submodule.iSup_induction _
    (motive := fun s => ∃ t ∈ Q.part _ _ (L.thick X a c ·), ∀ l l', Q.eval (fun i u => l i u ∘ₗ X.O.proj (a • e.unit (L.u i))) ((L.sec X Q).eval l' s) = Q.eval (box l l') t)
    h (fun b s n => ?_) ⟨0, zero_mem _, by simp⟩ fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, fun _ _ => by simp only [map_add, b, d]⟩
  simp only [fun l' => k (Value.mem_sub.1 (mem_top (N := ⊤) (fun _ _ => id) n fun _ _ => trivial).1 l')]
  split; exacts [‹b = a› ▸ n, ⟨0, zero_mem _, by simp⟩]

variable (Λ X L) in
def thickened (z : G.O) [Central z] : Double Λ Unit z L X L X where
  sub Q N a c := .pi .univ fun _ => L.top X (L.sec X Q).toValue (L.top X Q N a) c ⊓ L.ideal X Q a c
  le m i := (m i trivial).1
  graded {Q N} f a := {
    stable c o s m i k := ⟨whole_top (whole_top f.whole a) c _ _ (m i k).1, have ⟨t, m, r⟩ := (m i k).2; ⟨_, whole_part (G.spare o) _ m, fun l l' =>
      (((congrArg _ (eval_op ..)).trans (eval_op ..)).trans (congrArg _ (r l l'))).trans (eval_op (𝔣 := L.square.frame) ..).symm⟩⟩
    kill c _ m := funext fun i => (fine_top (fine_top f a) c).kill _ (m i trivial).1
    fin c := have := (fine_top (L := L) (X := X) (fine_top (L := L) (X := X) f a) c).fin; inferInstance
    maps c d 𝔣 _ x k s m i n := by
      refine ⟨maps_top (whole_top f.whole a).stable c d k _ (m i n).1, (m i n).2.elim fun t ⟨m, r⟩ => ⟨_, ?_, r.right (thick_le m) (L.adm_between ..) k⟩⟩
      have := Q.toMod.maps_part (P := fun _ => (X.prod X).A) (𝔣 := L.square.frame) (H := fun _ => ⊤) (E := fun i => SetLike.coe (L.thick X a c i))
        (E' := fun i => SetLike.coe (L.thick X a d i)) trivial (L.adm_square X (L.adm_between X a a) (L.adm_between X c d)) fun _ _ m _ => mul_mem_thick m
      exact maps_sec (L := L.square) (X := X.prod X) this (fun i _ _ => tmul_mem (one_mem_between a i) (k i _ _)) t m }
  map {Q Q' f _ _ _ _ _} o m n i k := ⟨top_map o.tens.hom (m i k).1 fun l' => top_map o.hom (Value.mem_sub.1 (m i k).1.1 l') (n i l'), have ⟨t, m, r⟩ := (m i k).2
    ⟨Q.map _ _ _ Q' f t, mem_part.2 fun l z => by rw [o.hom.eval, mem_part.1 m l z, map_zero], fun l l' =>
      (((congrArg _ (o.tens.hom.eval ..)).trans (o.hom.eval ..)).trans (congrArg f (r l l'))).trans (o.hom.eval ..).symm⟩⟩
  ops K M u _ _ a _ c s mem k m i n := by
    have hom {u : End Λ (L.sec X (K.value M))} (m : K.IsOp M u) : (L.sec X (K.value M)).toValue.Hom (L.sec X (K.value M)).toValue u := m.local.1.hom
    have top := top_map (hom mem) (m i n).1 fun l => k _ (Value.mem_sub.1 (m i n).1.1 l)
    refine ⟨top, mem_ideal ?_ top⟩
    suffices ∀ s ∈ ⨆ a : ℤ, L.ideal X (K.value M) a c, ∃ t ∈ ⨆ a : ℤ, L.ideal X (K.value M) a c, ∀ l, (L.sec X _).eval l t = u ((L.sec X _).eval l s) from
      have ⟨t, m, q⟩ := this _ (Submodule.mem_iSup_of_mem a (m i n).2); Set.mem_of_eq_of_mem (Tens.ext fun l => ((hom mem).eval ..).trans (q l).symm) m
    refine Subring.closure_induction (p := fun (u : End Λ (L.sec X (K.value M))) _ => ∀ s ∈ ⨆ a : ℤ, L.ideal X (K.value M) a c, ∃ t ∈ ⨆ a : ℤ, L.ideal X (K.value M) a c,
      ∀ l, (L.sec X _).eval l t = u ((L.sec X _).eval l s)) ?_ (fun _ _ => ⟨0, zero_mem _, fun _ => map_zero _⟩) (fun s m => ⟨s, m, fun _ => rfl⟩)
      (fun _ _ _ _ x y s m => have ⟨_, a, b⟩ := x s m; have ⟨_, c, d⟩ := y s m; ⟨_, add_mem a c, fun l => (map_add ..).trans (congrArg₂ _ (b l) (d l))⟩)
      (fun _ _ x s m => have ⟨_, a, b⟩ := x s m; ⟨_, neg_mem a, fun l => (map_neg ..).trans (congrArg _ (b l))⟩)
      (fun u _ _ _ x y s m => have ⟨_, a, b⟩ := y s m; have ⟨_, c, d⟩ := x _ a; ⟨_, c, fun l => (d l).trans (congrArg u (b l))⟩) mem
    rintro _ ⟨x, has, rfl⟩ s m
    refine ⟨_, ?_, fun l => (hom (Subring.subset_closure ⟨x, has, rfl⟩)).eval l s⟩
    obtain ⟨H, n, ad, mx⟩ := has
    refine (?_ : _ ≤ (⨆ a : ℤ, L.ideal X (K.value M) a c).comap ((L.sec X (K.value M)).map _ _ _ (L.sec X (K.value M)).toValue ((K.free M).smul x))) m
    refine iSup_le fun a s ⟨t, m, r⟩ => Submodule.mem_iSup_of_mem (p := fun a : ℤ => L.ideal X (K.value M) a c) (a + n)
      ⟨_, ?_, Agrees.left (M := K.half M) r (thick_le m) ad (L.adm_whole X n) mx⟩
    exact ((K.half M).maps_part (P := fun _ => (X.prod X).A) (𝔣 := L.square.frame) (E := fun i => SetLike.coe (L.thick X a c i))
      (E' := fun i => SetLike.coe (L.thick X (a + n : ℤ) c i)) ad (L.adm_square X (L.adm_between X a (a + n : ℤ)) (L.adm_between X c c)) fun _ _ m _ => mul_mem_thick m).smul
        (fun i => lTensor_mem (mx i) fun _ m => tmul_mem (by rwa [Int.cast_add, between_add]) (one_mem_between c i)) m

end GaussianVarieties.Contract.Layout
