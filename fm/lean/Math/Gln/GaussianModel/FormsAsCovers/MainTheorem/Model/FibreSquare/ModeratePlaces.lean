import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ShtukaField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.SiuInequality
import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.PlanarPlaces

noncomputable section
namespace FormsAsCovers.Summit.Square
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Grand Grand.Volume Grand.Place Grand.Toric FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety FormsAsCovers.Period
open GaussianFoundations.Laurent (Op Products OpHom UltraPower)
open QuaternionForms (Within)
open GaussianTensorProducts.Product.Transfer (free_of)
open scoped Grand.Volume

section
variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {m d : ℕ} {Y : Numbers E m} {S : Set (Val E)}

theorem map_mem_nef (f : E' →+ E) {x} (h : x ∈ nef E') : Chow.map f x ∈ nef E :=
  Subsemiring.closure_le (t := (nef E).comap (Chow.map f).toRingHom).2 (Set.image_subset_iff.2 fun _ p => ((free_of p).map f).nef) h

theorem livesOn_comap (h : LivesOn Y S) (f : E' →+ E) : LivesOn (Y.comap f) ((·.comp f) '' S) := fun D t z anti lim x n => by
  simpa only [Numbers.comap_num, map_mul, Chow.map_of f (t _)] using
    h (fun k => (t k).comp f) (fun k _ => z k _) (fun _ _ l _ => anti l _) (fun G m => lim _ ⟨G, m, rfl⟩) (map_mem_nef f n)

theorem livesOn_trivial [Module ℚ E] (h : LivesOn Y S) {s : Set E} (c : s.Countable) (t : s ⊆ Over.trivialUnits Y) : LivesOn Y {G ∈ S | ∀ φ ∈ s, G φ = 0} := by
  choose! N null le using t
  exact (Over.livesOn_null h (c.image fun φ => @N φ) (Set.forall_mem_image.2 null)).mono fun G => .imp_right fun z φ i =>
    abs_nonpos_iff.1 ((le i G).trans_eq (z _ ⟨φ, i, rfl⟩))

def HasOrders (𝓕 : Powers.Factor) (T : Set (Val 𝓕.E)) : Prop := ∀ (S : ModeratePlaces (listed 𝓕.H) (hyperfilter ℕ)) (s : Set 𝓕.E), s.Countable →
  ∀ᵐ x ∂S.μ, ∃ G ∈ T, ∀ ψ ∈ s, G ψ = S.order (𝓕.u ψ) x

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Powers.Factor}
  {φ : Powers.Flow k} (𝓚 : Powers.Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable Variety.late (𝓚.ruler R)) (e : 𝓢.D = m)

theorem livesOn_orders (dim : m = d + 1) (const : ∀ j (A : Ω.Sub (Unit ⊕ Unit)), k A → ∃ B, (𝓕 j).k B ∧ 𝓚.emb j B = A) {T : ∀ j, Set (Val (𝓕 j).E)}
    (h : ∀ j, T j = .univ ∨ HasOrders (𝓕 j) (T j)) : LivesOn (𝓚.numbers 𝓢 e) {G | ∀ j, -G.comp (.single _ j) ∈ T j} := by
  obtain ⟨Q, q, z, same⟩ := exists_nonneg (IsPolytope.sum (s := .univ) fun j _ => Powers.isPolytope_lift (R j).polytope)
  have big : 0 < Volume.vol (𝓚.numbers 𝓢 e) Q := by rw [Volume.vol, same, ← Volume.vol, 𝓚.vol_ruler]; exact one_pos
  obtain ⟨R⟩ := (counts 𝓚 𝓢 e).nonempty_room dim q z big
  choose eq _ _ places using fun j => (holds 𝓚 𝓢 e j (const j) q z big).exists_orders R (𝓕 j).isUnits
  have r (j) := (𝓕 j).isUnits.agrees_rep
  let c j ψ := R.lim (ops (𝓚.emb j) fun i => ((𝓕 j).u ψ i).rep)
  have (ψ : ∀ j, (𝓕 j).E) (t : Finset J) : ∃ a b, (𝓚.monos 𝓢).Mono (∑ j ∈ t, Pi.single j (ψ j)) a ∧ UltraPower.mk _ a = R.j.hom b ∧ ∀ p (v : J → ℝ),
      (∀ j, c j (ψ j) ∈ (special p).finite ∧ Within (v j) (v j) (special p (c j (ψ j)))) → b ∈ (special p).finite ∧ Within (∑ j ∈ t, v j) (∑ j ∈ t, v j) (special p b) := by
    induction t using Finset.cons_induction with
    | empty => exact ⟨1, 1, Monos.one _, by simp, fun p _ _ => ⟨one_mem _, by rw [(special p).map_one]; exact ⟨isUnit_one, by simp, by simp⟩⟩⟩
    | cons j t _ ih =>
      obtain ⟨a, b, mono, same, w⟩ := ih
      simp only [Finset.sum_cons]
      exact ⟨_, c j (ψ j) * b, Monos.mul _ (𝓚.mono_op 𝓢 ⟨_, r j (ψ j), rfl⟩) mono, by rw [map_mul, map_mul, same, ← eq j (r j _)]; rfl, fun p v k =>
        ⟨mul_mem (k j).1 (w p v k).1, (special p).map_mul (k j).1 (w p v k).1 ▸ (k j).2.mul (w p v k).2⟩⟩
  choose a b mono same within using fun ψ => this ψ .univ
  simp only [Finset.univ_sum_single] at mono
  refine livesOn_of_ambient dim q z R.big R.dense (fun ψ => ?_) (fun ψ => R.sec (isPolytope_lin ψ) (same ψ) (.of_mono (mono ψ) (by simp))) fun μ _ mod s count => ?_
  · obtain ⟨b, -, i, -⟩ := Monos.inv _ (mono ψ)
    exact (QuaternionForms.SubAux.isUnit_map R.j.hom).1 (same ψ ▸ .of_mul_eq_one _ (map_mul_eq_one _ i))
  replace mod : R.Moderate 1 μ := by simpa [Room.Moderate, IsModerate] using mod
  have all (j : J) : ∀ᵐ p ∂μ, ∃ G ∈ T j, ∀ ψ ∈ s, c j (ψ j) ∈ (special p).finite ∧ Within (G (ψ j)) (G (ψ j)) (special p (c j (ψ j))) := by
    obtain ⟨-, S, f, t, w⟩ := places j 1 one_pos μ mod
    suffices ∀ᵐ p ∂μ, ∃ G ∈ T j, ∀ ψ ∈ (· j) '' s, G ψ = S.order ((𝓕 j).u ψ) (f p) by
      filter_upwards [this, (ae_ball_iff count).2 fun ψ _ => (mod.ae_finite (c j (ψ j))).and (w (r j (ψ j)))] with p ⟨G, m, e⟩ w
      exact ⟨G, m, fun ψ i => e _ ⟨ψ, i, rfl⟩ ▸ w ψ i⟩
    refine (h j).elim (fun u => ?_) fun h => t.eventually (h S _ (count.image _))
    have add {ψ χ a b} (x : (𝓕 j).isUnits.Agrees ψ a) (y : (𝓕 j).isUnits.Agrees χ b) :
        ∀ᵐ p ∂μ, S.order ((𝓕 j).u (ψ + χ)) (f p) = S.order ((𝓕 j).u ψ) (f p) + S.order ((𝓕 j).u χ) (f p) := by
      have k : R.lim (ops (𝓚.emb j) (a * b)) = R.lim (ops (𝓚.emb j) a) * R.lim (ops (𝓚.emb j) b) := R.j.hom.injective <| by
        rw [map_mul, ← eq j x, ← eq j y, ← eq j (x.mul y), ← map_mul]
        exact congrArg _ (funext fun i => map_mul (𝓚.op j) (ofMap (a i).1) (ofMap (b i).1))
      filter_upwards [w x, w y, w (x.mul y), mod.ae_finite (R.lim (ops (𝓚.emb j) a)), mod.ae_finite (R.lim (ops (𝓚.emb j) b))] with p x y z i j
      exact z.mean_pure.symm.trans ((congrArg QuaternionForms.mean ((congrArg _ k).trans ((special p).map_mul i j))).trans (x.mul y).mean_pure)
    simpa only [u, Set.mem_univ, true_and] using Over.exists_val (v := fun ψ p => S.order ((𝓕 j).u ψ) (f p)) (fun ψ χ => add (r j ψ) (r j χ)) (count.image (· j))
  filter_upwards [ae_all_iff.2 all] with p k
  choose G mem k using k
  refine ⟨-∑ j, (G j).comp (Pi.evalAddMonoidHom _ j), fun j => Set.mem_of_eq_of_mem (AddMonoidHom.ext fun ψ => ?_) (mem j),
    fun ψ m => by simpa using (within ψ p _ (k · ψ m)).2⟩
  simpa using Fintype.sum_eq_single (f := fun i => G i (Pi.single (M := fun j => (𝓕 j).E) j ψ i)) j (by simp +contextual)

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) (𝓗 : Setting L (base n)) (𝓒 : Powers.Factor)

def IsRound (c : Chain n) : Prop := Boundary.Bars.Whole c ∧ c.IsPlanar

def chains : ∀ j, Set (Val (Over.factors 𝓖 𝓗 𝓒 j).E)
  | some true => Chain.val '' {c | c.IsFixed ∧ IsRound c} | some false => Chain.val '' {c | c.IsFixed} | none => .univ

variable {𝓖} in
theorem hasOrders {m} (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) : ∀ j, chains 𝓖 𝓗 𝓒 j = .univ ∨ HasOrders _ (chains 𝓖 𝓗 𝓒 j)
  | none => .inl rfl
  | some false => .inr fun S s c => (Value.hasChains 𝓗 S s c).mono fun _ ⟨c, f, e⟩ => ⟨_, ⟨c, f, rfl⟩, e⟩
  | some true => .inr fun S t count => by
    choose s m e using fun j => (FarHeightComposite.forall_heights (P := fun h => ∃ s ∈ 𝓖.sights, h = s.height)).2 (fun s m => ⟨s, m, rfl⟩) _ (Place.listed_mem j)
    obtain ⟨B⟩ := Exponent.HasBasis.out n
    filter_upwards [Value.hasPlanar 𝓖 uses S _ (Set.countable_range B.fn), Value.ae_fixed_whole (funext e) S
      (fun j ψ => (𝓖.agrees (m j) ψ).mono_left Nat.hyperfilter_le_atTop) (count.union (Set.countable_range B.fn))] with x ⟨c', _, p, k⟩ ⟨c, f, w, h⟩
    exact ⟨_, ⟨c, ⟨f, w, p.of_val (Value.val_eq_of_basis B fun i => (h _ (.inr ⟨i, rfl⟩)).trans (k _ ⟨i, rfl⟩).symm)⟩, rfl⟩, fun σ m => h σ (.inl m)⟩

variable (n) in
def anomalies : Set (Joint n) := ⋃ a : (Fld n)ˣ, {(anomalyExponent a, -anomalyExponent (n := base n) a), ((anomalyExponent a).exponentFieldMirror, -(anomalyExponent (n := base n) a).exponentFieldMirror)}

theorem countable_anomalies : (anomalies n).Countable :=
  have : Countable (Fld n) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Fld n)ˣ := Units.val_injective.countable
  Set.countable_iUnion (by simp)

variable {𝓖 𝓗} {S : Total.Surface L n}

theorem exists_pair {G : Val (Total.Exponents 𝓖 𝓗 S)} (h : ∀ j, -G.comp (.single _ j) ∈ chains 𝓖 𝓗 _ j) (z : ∀ φ ∈ anomalies n, G (Total.exponent 𝓖 𝓗 S (φ, 0)) = 0) :
    ∃ p : Pair n, IsRound p.chain ∧ p.val = G.comp ((Total.exponent 𝓖 𝓗 S).comp (.inl ..)) := by
  obtain ⟨⟨c, ⟨f, r⟩, a⟩, c', f', b⟩ := And.intro (h (some true)) (h (some false))
  have e (φ : Joint n) : G (Total.exponent 𝓖 𝓗 S (φ, 0)) = c.val φ.1 + c'.val φ.2 := by
    rw [show (φ, 0) = -(((-φ.1, 0), 0) + ((0, -φ.2), 0) : Over.Wide n) by simp, map_neg, map_add, Over.exponents_left, Over.exponents_right, a, b, map_neg, map_add, neg_add]; rfl
  simp only [e] at z
  refine ⟨⟨c, c', f, f', fun a => ?_, fun a => ?_⟩, r, AddMonoidHom.ext fun φ => (e φ).symm⟩
  · exact (val_anomalyExponent c' a).symm.trans (.trans (by linarith [map_neg c'.val _ ▸ z _ (Set.mem_iUnion_of_mem a (.inl rfl))]) (val_anomalyExponent c a))
  · exact (val_fmirror_anomalyExponent c' a).symm.trans (.trans (by linarith [map_neg c'.val _ ▸ z _ (Set.mem_iUnion_of_mem a (.inr rfl))]) (val_fmirror_anomalyExponent c a))

variable [Subsingleton (NumberField.InfinitePlace (Fld n))] (T : Total.Core 𝓖 𝓗 S)

theorem anomalies_trivial {φ} (m : φ ∈ anomalies n) : Total.exponent 𝓖 𝓗 S (φ, 0) ∈ Over.trivialUnits T.count.all := by
  have key {ψ χ} : (∃ x y, 𝓖.isUnits.Agrees ψ x ∧ 𝓗.isUnits.Agrees χ y ∧ ∀ i, T.variety.left (x i).1.graph = T.variety.right (y i).1.graph) →
      Total.exponent 𝓖 𝓗 S ((ψ, -χ), 0) ∈ Over.trivialUnits T.count.all := fun ⟨_, _, a, b, e⟩ => Set.mem_of_eq_of_mem
    (funext (by rintro (_ | _ | _) <;> simp [Over.exponents]))
    (Over.mem_trivialUnits fun _ => vol_add_shared _ T.count.𝓢 T.count.dim (i := some true) (j := some false) a b e)
  obtain ⟨a, m⟩ := Set.mem_iUnion.1 m
  have share := shares_anomaly 𝓖 𝓗 (fun _ z => T.variety.legs z) a
  obtain rfl | rfl := m
  exacts [key share.1, key share.2]

theorem livesOn_round : LivesOn T.count.numbers {G | ∃ p : Pair n, IsRound p.chain ∧ p.val = G.comp (.inl ..)} :=
  (livesOn_comap (livesOn_trivial (livesOn_orders T.source.𝓚 T.count.𝓢 T.count.dim Joined.two_mul_frank (Cover.Model.Host.Has.exists_const _ ·)
    (hasOrders 𝓗 _ T.uses.choose_spec)) (countable_anomalies.image _) (Set.image_subset_iff.2 fun _ => anomalies_trivial T)) _).mono <|
      Set.image_subset_iff.2 fun _ h => exists_pair h.1 fun φ m => h.2 _ ⟨φ, m, rfl⟩

end FormsAsCovers.Summit.Square
